# One more pull in a Bernoulli bandit

Research manuscript prepared for Jonathan Radeck with OpenAI Codex, 30 December 2026.

**Abstract.** Consider two independent beta–Bernoulli arms. Suppose the arm with lower concentration also has the lower or equal prior mean $x$. If starting on this arm is optimal at a horizon of $m$ pulls and $m(1-x)\le1$, it is strictly optimal at $m+1$ pulls. No positive minimum gap between the concentrations is required. The proof reduces the comparison to a stopping problem on the other arm. We bound the change in its value after one success by a sum over possible failure positions. The remaining scalar inequalities have an exact certificate involving 2,260 integer coefficients.

## 1. Statement and background

An arm $Z=(\alpha,\delta)$ has a success probability with distribution $\operatorname{Beta}(\alpha,\delta)$, where both shapes are positive real numbers. Given the probabilities, draws are independent, with reward one on success and zero on failure. The two probabilities are independent. The objective is to maximize the expected sum of rewards without discounting. Write $|Z|=\alpha+\delta$, $\mu Z=\alpha/|Z|$, $Z^+=(\alpha+1,\delta)$ and $Z^-=(\alpha,\delta+1)$.

Write $D_m(U,V)$ for the optimal value with the first pull prescribed on $U$ minus that with the first pull prescribed on $V$. The horizon $m$ **includes** the prescribed pull. Put
$$
 A=(a,b),\quad B=(c,d),\quad s=a+b,\quad t=c+d,\quad x=a/s,\quad y=c/t.
$$

**Theorem.** For every integer $m\ge1$,
$$
 \boxed{\,s<t,\qquad x\le y,\qquad m(1-x)\le1,\qquad
          D_m(A,B)\ge0\quad\Longrightarrow\quad D_{m+1}(A,B)>0.\,} \tag{1}
$$

The result concerns the change in optimal first choice as the horizon increases. [D. A. Berry's Conjecture B](https://doi.org/10.1214/aoms/1177692553) asks for optimality of the first arm at all horizons when $s\le t$ and $x\ge y$. The comparison in (1) allows $x<y$ and assumes optimality at the **same priors** one pull earlier. General horizon monotonicity fails, as shown by [Rishi Popawala, “Horizon monotonicity” in “What failed”](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/787933ceaec99e654b41e8f249cf93c6b4f5fb3b/PROOF.md#what-failed). The restriction $m(1-x)\le1$ refers to the expected number of failures in $m$ pulls all taken on $A$.

The proof uses Berry's interchange and ordering arguments and [Liuning Peng's run scores](https://github.com/Magicalliuning/math-research-supplements/blob/f344291a51ae1d0513a7f5e04bc4ae5740848955/increments/berry/runs.md). The reduction to a stopping problem in Section 3 and the corollary below arose in parallel work for Jonathan Radeck with OpenAI Codex on a neutral observation, an increase of concentration at fixed mean. We include all required arguments. The success comparison in Section 4 is the main estimate.

**Corollary.** Let $C=(s'x,s'(1-x))$ with $s<s'\le t$. Under $x\le y$ and $m(1-x)\le1$,
$$
                   D_m(C,B)\ge0\quad\Longrightarrow\quad D_{m+1}(A,B)>0.
$$
This includes $s'=s+1$ whenever $s+1\le t$.

## 2. Run comparisons

Use $[u]_+=\max(u,0)$. Write $\mathbb E_U$ for averaging over a single posterior update $U'$ of $U$. Comparing both prescribed starts to one pull on each arm followed by optimal play gives
$$
 D_1(U,V)=\mu U-\mu V,\qquad
 D_{r+1}(U,V)
   =\mathbb E_U [D_r(U',V)]_+-\mathbb E_V [D_r(V',U)]_+ .         \tag{2}
$$
In the first term one releases the second pull after starting on $U$. The second term does the same after starting on $V$. With both pulls prescribed, the orders have equal value.

Increasing the first shape of $U$ or decreasing its second shape strictly increases $D_r(U,V)$. Indeed the assertion holds for one pull. At the induction step the own success child has larger gap than the failure child, so giving the success child more weight cannot lower the first expectation in (2). All own child gaps increase strictly and all rival ones decrease strictly by induction. Before the change at least one of $D_r(U^+,V)$ and $D_r(V^+,U)$ is strictly positive, by comparison with $D_r(U,V)$ and its negative. Thus at least one of the two expectations changes strictly in the required direction.

If $D_{r+1}(U,V)\ge0$, then $D_r(U^+,V)>0$. Otherwise both positive parts in the first term of (2) vanish and the second term is strictly positive. Consequently prescribing the first arm until its first failure, inclusive, or until time runs out preserves the set of optimal first choices. Call such a prescription a run.

Define
$$
 P_r(Z)=\prod_{i=0}^{r-1}\frac{\alpha+i}{|Z|+i},\qquad
 P_r=P_r(A),\qquad P_0(Z)=1 .
$$
Let $T_r(U,V)$ be the optimal value with a run on $U$ prescribed first. Put $S_r(U,V)=[T_r(U,V)-T_r(V,U)]_+$, including $S_0=0$. Peng's run scores in our notation are
$$
 R_r(U,V)=P_r(U)+\sum_{j=1}^r
       (P_{j-1}(U)-P_j(U)) S_{r-j}(U_j,V),
$$
where $U_j$ is the posterior after $j-1$ successes and one failure. Then
$$
 T_r(U,V)-T_r(V,U)=R_r(U,V)-R_r(V,U).
$$
Indeed prescribe two runs in opposite orders, then optimize, using the same two streams of observations in both orders. If the two failures fit, both reward totals through the failures and both continuation states coincide. Otherwise each total is $r-1$ plus the indicator that the first arm gives $r$ consecutive successes. Releasing the second run constraint adds the sum in the definition of $R_r$ since the unrestricted value is the larger of the two run values. This proves the identity for $r\ge1$, and both sides vanish at $r=0$.

Splitting the first run at its first pull gives
$$
 \begin{aligned}
 R_0(U,V)&=1,\\
 R_{r+1}(U,V)&=(\mu U)R_r(U^+,V)+(1-\mu U) S_r(U^-,V),\\
 S_r(U,V)&=[R_r(U,V)-R_r(V,U)]_+ .
 \end{aligned}                                                    \tag{3}
$$
In particular $R_r(U,V)\ge P_r(U)$ and the difference of run scores has the sign of $D_r(U,V)$ for $r\ge1$, including equality. Also $S_r(U,V)=0$ whenever even $r-1$ successes on $U$ give posterior mean at most $\mu V$. To see this, drop the nonpositive term in (2) and iterate the resulting bound on the positive part down to one pull.

## 3. A stopping problem on the second arm

For fixed $A$ define
$$
 f_0(Z)=1,\qquad
 f_{r+1}(Z)=(\mu Z)f_r(Z^+)+(1-\mu Z)[f_r(Z^-)-P_r]_+.           \tag{4}
$$
For $0\le r\le m+1$ the following formulas hold.
$$
 \begin{array}{ll}
 R_r(A,Z)=P_r & \text{if }\mu Z\ge x,\\
 R_r(Z,A)=f_r(Z) & \text{if } |Z|\ge s,\\
 f_r(Z)=P_r(Z)\le P_r & \text{if } |Z|\ge s,\ \mu Z\le x.
 \end{array}                                                       \tag{5}
$$
For the first identity consider the first failure on $A$. In any record of length $i\le m$ with at least one failure, the posterior mean is at most
$$
                  x+\frac{i(1-x)-1}{s+i}\le x .
$$
Even if every subsequent pull before the last succeeds, the terminal mean is at most $\mu Z$. The last observation in Section 2 makes every failure contribution to $R_r(A,Z)$ zero. The same calculation for $\mu Z\le x$, replacing its initial mean by the upper bound $x$ at fixed concentration, proves $R_r(Z,A)=P_r(Z)$. For $|Z|\ge s$ the factors in this product are at most the corresponding ones for $A$.

Now induct in (3) for $R_{r+1}(Z,A)$ when $|Z|\ge s$. At the failure child with $\mu Z^-\ge x$ the subtracted score $R_r(A,Z^-)$ equals $P_r$. When $\mu Z^-<x$ the positive part vanishes both for subtraction of $P_r$ and for subtraction of $R_r(A,Z^-)\ge P_r$, by the preceding calculation. This proves the remaining statements in (5). In particular,
$$
                 |Z|\ge s,\quad f_r(Z)>P_r\quad\Longrightarrow\quad\mu Z>x.
                                                                    \tag{6}
$$

For $m=1$ the assumptions in (1) give $x=y$ and (2) gives $D_2=x(1-x)(1/(s+1)-1/(t+1))>0$. If $x=y$ and $m\ge2$, (5) gives $P_{m+1}(A)>P_{m+1}(B)$ by strict comparison of the factors after the first. This proves (1) in that case.

Henceforth $m\ge2$ and $x<y$. The assumptions yield
$$
                    P_m(B)\le f_m(B)\le P_m .                     \tag{7}
$$
Since $D_m(B^-,A)<0$, the failure term for the rival in (3) vanishes. It suffices to prove
$$
                              y f_m(B^+)<P_{m+1}.                   \tag{8}
$$

The corollary follows from (1) and (5). Indeed decreasing $s'$ to $s$ at fixed $x$ increases each $P_r$ weakly. By (4) it decreases each $f_r$ weakly, since the subtracted costs increase. Thus $D_m(C,B)\ge0$ implies $D_m(A,B)\ge0$.


## 4. Bounding the effect of one success

For $Z=(\alpha,\delta)$ define
$$
 L_r(Z)=\frac{\alpha+r}{|Z|+r},\qquad
 W_r(Z)=(\mu Z)f_r(Z^+)-L_r(Z)f_r(Z).
$$
Here $L_r$ is the posterior mean after $r$ consecutive successes. Let $B_i$ be the posterior after the first $i$ observations of a stream sampled from the predictive law of $B$. The event $E_i$ requires a failure at position $i$ and $f_{m-i}(B_i^+)>P_{m-i}$. There is no condition on prior stopping decisions.

**Lemma.** The following estimate holds.
$$
 (t+m)W_m(B)\le
   \sum_{i=1}^{m-1}(m-i)P_{m-i}
           \mathbb E[{\bf1}_{E_i}(1-\mu B_i)].                    \tag{9}
$$

**Proof.** We have $W_0=W_1=0$. Write $u=\mu Z$, $u_-=\mu Z^-$, $L=L_{r+1}(Z)=L_r(Z^+)$ and $L_-=L_r(Z^-)$. Since $u(1-\mu Z^+)=(1-u)u_-$, expanding (4) gives
$$
 W_{r+1}(Z)=u W_r(Z^+)+(1-u)
     \left(u_- [f_r(Z^{-+})-P_r]_+-L[f_r(Z^-)-P_r]_+\right).       \tag{10}
$$
The parenthesis is nonpositive if $f_r(Z^{-+})\le P_r$. Otherwise it is at most
$$
 W_r(Z^-)+(L_--u_-)P_r,\qquad
 L_--u_-=\frac{r(1-u_-)}{|Z|+1+r}.
$$
Indeed $L_- f_r(Z^-)-L[f_r(Z^-)-P_r]_+\le L_-P_r$ since $L_-\le L$. Iterate to $W_1$ on the stream. At a failure in position $i$ the remaining index is $r=m-i$, and the displayed denominator always equals $t+m$. The cost contributions are nonnegative, so discarding any restrictions from earlier positions gives the upper bound (9). $\square$

Put
$$
 \begin{aligned}
 e&=1-x,& z&=me\le1,& \eta&=1/m,&\beta&=s/m,\\
 w&=t(y-x)>0,&
 v&=(t+m)(L_m(A)-L_m(B))=\frac{(t-s)em}{s+m}-w .
 \end{aligned}
$$
By (7), the definition of $W_m$ and $P_{m+1}=P_m L_m(A)$, it suffices for (8) that
$$
                         (t+m)W_m(B)<v P_m .                       \tag{11}
$$
The next section gives a lower bound for $v$ using only the two all-success probabilities. We then compare the individual failure contributions with that bound.

## 5. Estimates from all-success probabilities

Set $\lambda=v/w$. For $0\le i\le m$ let $u_i=(t-s)e\,i/(s+i)$, so $u_m=w+v>0$. Apply $\log r\ge1-1/r$ to the ratios of the factors in $P_m(B)/P_m(A)$. The right side for factor $i$ is $(w-u_i)/(c+i)$. Thus (7) gives
$$
                        \sum_{i=0}^{m-1}\frac{w-u_i}{c+i}\le0 .
$$
The weighted mean of the increasing $u_i$ with decreasing weights $1/(c+i)$ is at most their arithmetic mean, as follows by summing pairwise differences. Therefore
$$
 \frac{v}{v+w}\ge\frac1m\sum_{i=0}^{m-1}
            \frac{\beta(1-i/m)}{\beta+i/m}\ \ge\eta .             \tag{12}
$$
In particular $v>0$ and $\lambda\ge1/(m-1)$. Write
$$
 A_0=\beta+(1+\beta)\lambda,\qquad
 d=\beta z+w A_0,\qquad t=(d+w)/e .                               \tag{13}
$$
The last two equalities follow by solving the definitions of $v,w$.

We need sharper bounds for $m\ge3$. Define
$$
 \begin{aligned}
 M&=\frac{1+\eta}{3},&
 S&=\frac{(1+\eta)(1-2\eta)}{18},&
 U&=\frac{7+4\eta}{15},\\
 H&=\beta+M-\frac{S}{\beta+U},&
 H'&=\beta+1-M-\frac{S}{\beta+1-U},\\
 \rho&=\eta+\frac{(1-\eta)\beta}{2H},&
 \lambda_*&=\frac{\rho}{1-\rho},&
 \mathcal L&=\frac1{1-\eta}-\frac1{2H'}.
 \end{aligned}
$$
Then
$$
        \lambda\ge\lambda_*,\qquad
             0<-\log P_m\le\mathcal L<2 .                         \tag{14}
$$

To prove this, let $X=i/m$ for $1\le i<m$ with probabilities $2(1-i/m)/(m-1)$. Summation of powers gives
$$
 \mathbb EX=M,\qquad \mathbb EX^2=(1+\eta)/6,\qquad
 \mathbb EX^3=(1+\eta)(3-2\eta^2)/30 .
$$
Hence $\mathbb E(X-M)^2=S$ and $\mathbb E[X(X-M)^2]=SU$. For any real $q$, Cauchy–Schwarz gives
$$
 1\le\mathbb E\frac1{\beta+X}\,
       \mathbb E[(\beta+X)(1-q(X-M))^2]
   =\mathbb E\frac1{\beta+X}
       \big(\beta+M-2qS+q^2 S(\beta+U)\big).
$$
Use $q=1/(\beta+U)$ to obtain $\mathbb E[1/(\beta+X)]\ge1/H$. Also $H>\beta$ since $X>0$ and the mean of $1-q(X-M)$ is one. Replacing $X$ by $1-X$ gives $\mathbb E[1/(\beta+1-X)]\ge1/H'$ and $H'>\beta$. The term $i=0$ in (12) contributes $\eta$. The other terms contribute at least $(1-\eta)\beta/(2H)$. This proves the first inequality in (14).

Since $-\log(1-eu)\le u\eta/(1-\eta)$ for $0\le u\le1$, we obtain
$$
 -\log P_m\le\frac{\eta}{1-\eta}\sum_{i=0}^{m-1}\frac{s}{s+i}
       =\frac1{1-\eta}-\frac12\mathbb E\frac1{\beta+1-X}
       \le\mathcal L<2 .
$$
Here $\eta\le1/3$. For fixed $\eta$, $\mathcal L$ is increasing in $\beta$, as is $\lambda_*$. For the latter, use
$$
 H-\beta\,\partial_\beta H
          =M-S\frac{2\beta+U}{(\beta+U)^2}\ge M-S/U>0
$$
by the same positive square at $\beta=0$. As $\beta\to\infty$, $\lambda_*$ tends to $(1+\eta)/(1-\eta)$.


## 6. Failure positions

At an event $E_i$ write $r=m-i$ and let $j$ be the number of failures in the first $i$ positions. By (6), $\mu B_i^+>x$. Consequently
$$
 1\le j<w+(i+1)e=w+z-e(r-1),\qquad
             1-\mu B_i<e\left(1+\frac1{t+i}\right).               \tag{15}
$$
In particular $w>(r-1)\eta$ since $z\le1$. If there are no possible events then (9) proves (11). Otherwise let $K$ be the largest $r$ with a possible $E_{m-r}$. Thus $1\le K\le m-1$. When $w\le1$ each such failure must be the first, since $j<2$.

### A single possible position

Suppose $K=1$ and $w\le1$, or $m=2$ with arbitrary $w$. Only a first failure at $i=m-1$ can contribute. Return to the parenthesis in (10) at $r=1$. At this failure the parenthesis is at most
$$
       (\mu B_i)[\mu B_i^+-x]_+
          =(\mu B_i)\frac{[w+z-1]_+}{t+m}\le(\mu B_i)\frac w{t+m}.
$$
The probability of $m-2$ successes followed by a failure, multiplied by $\mu B_i$, is $P_m(B)d/(c+m-1)$. Using (7), $d/c=(1-y)/y\le1/(m-1)$ and (12), we obtain
$$
 \frac{(t+m)W_m(B)}{P_m}\le w\frac d{c+m-1}<\frac w{m-1}\le v.
$$
This proves (11) in these cases.

### Remaining cases

Now $m\ge3$ and $w\ge\eta$. In view of (9) it suffices to show
$$
 \frac{\mathcal R}w<\lambda,\qquad
 \mathcal R=\frac1{P_m}\sum_{r=1}^{m-1}rP_r\,
             \mathbb E[{\bf1}_{E_{m-r}}(1-\mu B_{m-r})].           \tag{16}
$$
Set $D=\beta+A_0$. We will use the function
$$
            g(u,v,h)=\frac{u}{u+v}\left(1+\frac{h}{u+v+h}\right)
$$
for $u,v>0$ and $0\le h\le v$. It increases in $u$ and $h$ and decreases in $v$. For the derivative in $u$ one uses
$$
     \frac{v}{(u+v)^2}\ge\frac{u}{u+v}\frac h{(u+v+h)^2}.
$$

### Case I. $w>1$

The unconditional failure probability at any fixed position is $d/t$. With (15), the bound $1+1/(t+i)\le1+1/(t+1)$ and (13), we obtain
$$
 \frac{\mathcal R}w\le\frac{z^2}w g(d,w,e)\,T,\qquad
 T=\frac{1-\eta}2+\frac{1-\eta^2}6\frac{2\mathcal L}{2-\mathcal L}.
$$
Indeed the consecutive ratios of $P_r$ increase, so $P_r\le P_m^{r/m}$. The secant bound for the exponential gives
$$
 P_r/P_m\le1+(1-r/m)(1/P_m-1),\qquad
 1/P_m-1\le\exp(\mathcal L)-1\le\frac{2\mathcal L}{2-\mathcal L}.
$$
The last inequality follows by differentiating $\log((2+u)/(2-u))-u$ on $[0,2)$. The sums of $r/m^2$ and $r(1-r/m)/m^2$ over $1\le r<m$ equal $(1-\eta)/2$ and $(1-\eta^2)/6$, respectively.

Increase $z$ to one and $e$ to $\eta$ in (13) and $g$. Then $d=\beta+w A_0$, and both factors of $g(\beta+w A_0,w,\eta)$ decrease with $w$ at fixed $\beta,\lambda,\eta$. Using $1/w<1$ and replacing $w$ by one, it suffices to prove
$$
                 \frac{D(D+1+2\eta)}{(D+1)(D+1+\eta)}T\le\lambda. \tag{I}
$$

### Cases II and III. $w\le1$, $K\ge2$

The probability of the first failure at $i=m-r$ is $P_{i-1}(B)d/(t+i-1)$. Using (15) in (16) gives the strict bound
$$
 \frac{\mathcal R}w<
    \frac{\eta^2 z^2}w\sum_{r=1}^K
       r C_r\,\frac{P_{m-r-1}(B)P_r}{P_m},\qquad
 C_r=g\big(d,w+z(1-(r+1)\eta),e\big).                              \tag{17}
$$
The strictness follows from a nonempty event, and all other terms may be included in the upper bound. The second argument of $g$ is at least $w>\eta$.

**Case II, $m\ge8$.** At $r=K$ the first inequality of (15) implies $w+z-e(K+1)>1-2e$. Therefore for $1\le r\le K$,
$$
 C_r\le g(D,1-2\eta,\eta)
     =\frac{D(D+1)}{(D+1-2\eta)(D+1-\eta)},
$$
using $d\le D$. By log convexity of both success sequences and (7),
$$
       \frac{P_{m-r-1}(B)P_r}{P_m}
            \le P_m^{-1/m}\le1/x\le1/(1-\eta).
$$
Put $u=(K-1)\eta$, so $\eta\le u\le1-2\eta$ and $w>u$. We have
$$
 \frac{\eta^2 K(K+1)}{2w(1-\eta)}
 \le\frac{(u+\eta)(u+2\eta)}{2u(1-\eta)}
 \le\frac1{2(1-2\eta)}.
$$
The middle function is convex in $u$. Its endpoint values are $3\eta/(1-\eta)$ and $1/(2(1-2\eta))$, with the latter larger for $\eta\le1/8$. Thus it suffices to prove
$$
 \frac{D(D+1)}{(D+1-2\eta)(D+1-\eta)}\frac1{2(1-2\eta)}\le\lambda . \tag{II}
$$

**Case III, $3\le m\le7$.** In (17) use
$$
 \frac{P_r}{P_m}\le Q_r=\prod_{i=r}^{m-1}\frac{m\beta+i}{(m-1)\beta+i}.
$$
This follows from $e\le1/m$. Bound $P_{m-r-1}(B)$ by one except for $m=3,r=1$. There $P_1(B)=y\le1-z/9$, since
$$
             \frac d{d+w}\ge\frac{A_0}{1+A_0}
                          \ge\frac{\lambda}{1+\lambda}\ge1/3 .
$$
We can now replace $z$ by one in the bound. Indeed put $q_r=1-(r+1)\eta\ge0$. At fixed $w,\beta,\eta,\lambda$ the factors
$$
           \frac{zd}{d+w+zq_r},\qquad
           1+\frac{\eta z}{d+w+z(q_r+\eta)}
$$
increase with $z$ by (13). The remaining factor $z$ or $z(1-z/9)$ increases as well. After this replacement $C_r/w$ decreases with $w$ since $d/w=\beta/w+A_0$ decreases while both denominators increase. Replace $w$ by $u=(K-1)\eta$. With
$$
 d_*=\beta+u A_0,\qquad B_r=d_*+u+1-(r+1)\eta,\qquad
 h_r=\begin{cases}8/9&m=3,\ r=1,\\1&\text{otherwise},\end{cases}
$$
it suffices to prove the following inequalities for $2\le K\le m-1$.
$$
 \frac1{m(K-1)}
     \sum_{r=1}^K r h_r Q_r
         \frac{d_*(B_r+2\eta)}{B_r(B_r+\eta)}
                           \le\lambda .                            \tag{III}
$$

### Reduction to $\lambda=\lambda_*$

For fixed $\lambda,\eta$, the left sides in (I), (II) and (III) are nondecreasing in $\beta$. For (I) and (II) use monotonicity of $g$ and of $\mathcal L$. In (III) each $Q_r$ is increasing, and the final fraction is $g(d_*,B_r-d_*,\eta)$ with $B_r-d_*\ge\eta$ independent of $\beta$.

It thus suffices to check these three families at $\lambda=\lambda_*(\beta,\eta)$. Indeed if $\lambda<(1+\eta)/(1-\eta)$, increase $\beta$ until equality in (14) for $\lambda$. This is possible by continuity, strict increase and the limit in Section 5. For larger $\lambda$ or equality with the limit, let $\beta\to\infty$ at fixed $\lambda$. The limiting left sides are independent of this fixed $\lambda$, since $D$ and $d_*$ tend to infinity and the corresponding $g$ factors tend to one. The same limits are obtained along $\lambda=\lambda_*$, whose limiting right side is at most the desired $\lambda$.


## 7. Exact polynomial certificate

The accompanying [horizon_certificate.py](horizon_certificate.py) verifies the finite coefficient comparisons below using integers and the Python standard library. Running `python horizon_certificate.py` requires Python 3.8 or later. We give the construction explicitly so it can also be checked independently.

### Numerators

Write
$$
 \begin{aligned}
 p&=15\beta+7+4\eta,&q&=15\beta+8-4\eta,\\
 a_0&=2(3\beta+1+\eta)p-5(1+\eta)(1-2\eta),\\
 c_0&=2(3\beta+2-\eta)q-5(1+\eta)(1-2\eta),\\
 l&=2\eta a_0+6(1-\eta)\beta p,&
 n&=(1-\eta)(2a_0-6\beta p).
 \end{aligned}
$$
Then $\lambda_*=l/n$. We have $H=a_0/(6p)>\beta$ and $H'=c_0/(6q)>\beta$, so the denominators are positive. Put $a_*=2\beta n+(1+\beta)l$, giving $D=a_*/n$ at $\lambda=\lambda_*$. In case I let
$$
 \begin{aligned}
 p_0&=c_0-3(1-\eta)q,&q_0&=(1-\eta)c_0,\\
 T_N&=3(1-\eta)(2q_0-p_0)+2(1-\eta^2)p_0,&T_D&=6(2q_0-p_0).
 \end{aligned}
$$
Thus $\mathcal L=p_0/q_0$ and $T=T_N/T_D$, with $T_D>0$ by (14). The first two required polynomials are
$$
 \begin{aligned}
 F_{\rm I}&=T_D l(a_*+n)(a_*+(1+\eta)n)-T_N n a_*(a_*+(1+2\eta)n),\\
 F_{\rm II}&=2(1-2\eta)l(a_*+(1-2\eta)n)(a_*+(1-\eta)n)-n a_*(a_*+n).
 \end{aligned}
$$
Their nonnegativity gives (I) and (II), respectively.

For (III) replace $l,n$ by $m^3 l(\beta,1/m),m^3 n(\beta,1/m)$ so both are integer polynomials. Let
$$
        a'=m\beta n+(K-1)(\beta n+(1+\beta)l),\qquad
         Z_r=a'+(m+K-r-2)n.
$$
Since $d_*=a'/(mn)$ and $B_r=Z_r/(mn)$, define
$$
 \frac{U_r}{V_r}=
 r h_r \frac{a'(Z_r+2n)}{Z_r(Z_r+n)}
             \prod_{i=r}^{m-1}\frac{m\beta+i}{(m-1)\beta+i}.
$$
Multiply all numerators and all denominators as written, with $h_r=8/9$ or $1/1$ and no cancellation. Use
$$
 F_{m,K}=m(K-1)l\prod_{r=1}^K V_r
          -n\sum_{r=1}^K U_r\prod_{\substack{1\le i\le K\\i\ne r}}V_i .
$$
Here each $V_r$ is positive. Nonnegativity of $F_{m,K}$ gives (III).

### Cells and coefficient test

Use $k=3$ in I and $k=8$ in II. It suffices to cover $\beta\ge0$, $0\le\eta\le1/k$. For III the variable $\eta$ is absent and we set $k=1$. Compactify by $u=\beta/(1+\beta)$ and $v=k\eta$. The cells below are indexed by triples $(i,j,N)$ for the squares
$$
        [i/N,(i+1)/N]\ \times\ [j/N,(j+1)/N].
$$
In III only the first interval matters. For a polynomial $F$ of separate degrees $(a_1,b_1)$ substitute
$$
      \beta=\frac{i+(i+1)X}{N-i+(N-i-1)X},\qquad
      \eta=\frac{j+(j+1)Y}{Nk(1+Y)} .
$$
Multiplying by the denominators raised to powers $a_1$ and $b_1$, respectively, gives a polynomial in $X,Y$. For a term $f_{pq}\beta^p\eta^q$ its contribution is
$$
 f_{pq}(i+(i+1)X)^p(N-i+(N-i-1)X)^{a_1-p}
       (j+(j+1)Y)^q(Nk(1+Y))^{b_1-q}.
$$
Expand by the binomial theorem and sum. All coefficients are nonnegative on each indicated cell. This proves nonnegativity for $X,Y\ge0$, hence throughout the cell by continuity at finite boundary points. The compactified edge $u=1$ is unnecessary.

* In I use $(0,0,1)$.
* In II split the unit square into quarters. Repeat the subdivision of the upper left remaining corner three more times. Equivalently take $(1,N-1,N),(1,N-2,N),(0,N-2,N)$ for each $N=2,4,8,16$ and include $(0,15,16)$.
* In III use $(i,0,4)$ for $0\le i<4$ when $m=3$. For other $m$ use $(0,0,1)$.

The results of the integer comparisons are as follows. In III the entries in the degree column list the univariate degrees for $K=2,\ldots,m-1$ in that order. The counts include all those values of $K$.

| Family | Degrees | Cells per polynomial | Coefficients | Zero | Negative |
|---|---|---:|---:|---:|---:|
| I | $(10,14)$ | 1 | 165 | 1 | 0 |
| II | $(8,12)$ | 13 | 1521 | 1 | 0 |
| III, $m=3$ | 17 | 4 | 72 | 0 | 0 |
| III, $m=4$ | 19, 26 | 1 | 47 | 0 | 0 |
| III, $m=5$ | 21, 29, 36 | 1 | 89 | 0 | 0 |
| III, $m=6$ | 23, 32, 40, 47 | 1 | 146 | 0 | 0 |
| III, $m=7$ | 25, 35, 44, 52, 59 | 1 | 220 | 0 | 0 |
| **Total** | | | **2260** | **2** | **0** |

This proves (I), (II) and (III). In I the replacement of $1/w$ by one was strict. In II and III the bound (17) was strict. We conclude (16), hence (11) and (8). This proves the theorem and corollary. $\square$

## Sources

* [D. A. Berry, “A Bernoulli Two-Armed Bandit”, *Annals of Mathematical Statistics* 43 (1972), 871–897](https://doi.org/10.1214/aoms/1177692553). Problem, interchange identity and order comparison.
* [Liuning Peng, run comparisons for Berry's bandit](https://github.com/Magicalliuning/math-research-supplements/blob/f344291a51ae1d0513a7f5e04bc4ae5740848955/increments/berry/runs.md). The run scores and recurrence in Section 2.
* [Rishi Popawala, work on Berry's conjecture, “What failed”](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/787933ceaec99e654b41e8f249cf93c6b4f5fb3b/PROOF.md#what-failed). The horizon question and a counterexample without the failure restriction.

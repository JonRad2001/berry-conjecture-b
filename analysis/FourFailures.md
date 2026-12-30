# Four expected failures in Berry's two-armed bandit

Mathematical argument by OpenAI Codex for Jonathan Radeck, 30 December 2026. A proof on paper for part of Conjecture B. The argument does not rely on an exhaustive search. It has not been formalized in Lean.

## 1. Statement

The two arms give conditionally independent Bernoulli observations, with independent Beta priors of positive real shapes. The objective is the expected sum of the next $N\ge1$ observations, without discounting. Write $s,t$ for the sums of the two shape parameters and $x,y$ for the prior means.

**Theorem.** Suppose
$$
             x\ge y,\qquad s\le t,\qquad N(1-x)\le4 .
$$
Then starting on the first arm is optimal. It is strictly better if $x>y$, or if $s<t$ and $N\ge2$.

The theorem concerns the actual number of pulls, including the first. In particular it applies for every pair of concentrations at mean $0.99$ through 400 pulls. The constant four is a sufficient bound. There is no suggestion that the rule fails later.

The starting points are [Berry's Conjecture B](https://doi.org/10.1214/aoms/1177692553), [Liuning Peng's run scores](https://github.com/Magicalliuning/math-research-supplements/blob/f344291a51ae1d0513a7f5e04bc4ae5740848955/increments/berry/runs.md) and the good records, active comparisons and counting by failures in [Rishi Popawala's Steps 7, 8 and 15](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/787933ceaec99e654b41e8f249cf93c6b4f5fb3b/PROOF.md). Step 15 gives the rule through roughly three expected failures. The argument below follows only those changes of arm forced by the run recurrence. A first bad record would then have to follow a very specific active two-failure record. We exclude that record using probabilities of zero and one failure. We make no priority claim.

## 2. Run comparisons

Use $C^+,C^-$ for the posteriors after one success or one failure. The first shape increases by one after success and the second after failure. The mean is denoted by $\mu C$. A record $c=(i,f)$ means $i$ observations including $f$ failures, and $|c|=i$. Write $C^c$ for the posterior, $C^{[r]}$ for the case of $r$ successes only, and $C_r$ for the posterior after $r-1$ successes and one failure. Define
$$
 P_m(C)=\Pr_C(\text{first }m\text{ observations succeed}),\qquad
 \pi_C(k)=P_k(C)-P_{k+1}(C).
$$
Here $P_0(C)=1$. If the concentration is $n$ and the failure shape is $z$, then
$$
 P_m(C)=\prod_{\ell=0}^{m-1}\frac{n-z+\ell}{n+\ell},\qquad
 \pi_C(k)=P_k(C)\frac z{n+k}.                                      \tag{1}
$$

Write $D_m(C,E)$ for the difference between the two optimal values with the first choice prescribed, first arm minus second, with $m$ pulls including the prescribed one. For $m=1$ this is $\mu C-\mu E$. Comparing both strategies with one pull on each arm followed by optimal play gives
$$
 D_{m+1}(C,E)=\mathbb E_C[D_m(C',E)]_+
                       -\mathbb E_E[D_m(E',C)]_+,\qquad m\ge1,
$$
where the expectations average the positive parts over the new posterior. An improvement of all predictive means after identical future observations cannot decrease $D_m$ for that arm. This follows by induction. The positive part after a success is at least that after a failure, by the induction hypothesis, so increasing the success probability also helps. For a strict improvement of all the means the conclusion is strict. Indeed the successful child of the improved arm either had nonnegative gap, or the successful child of its rival had strictly positive gap for that rival. At least one of the positive parts then changes strictly. In particular this applies to increases in mean at fixed concentration, and to increasing the success shape or decreasing the failure shape.

An optimal first choice stays optimal after success with one fewer pull. Otherwise both positive parts on its side would vanish and the rival's success term would be strictly positive. Consequently prescribing the first arm up to and including its first failure, or until time runs out, gives exactly the same optimal initial choices as prescribing just one pull. Call the value with that run prescribed $U_m(C,E)$ and the unrestricted value $V_m$. Put $S_m(C,E)=V_m-U_m(E,C)$. Then $S_m(C,E)>0$ exactly when $D_m(C,E)>0$. Also $S_0=0$.

Peng's run scores can be written as
$$
 R_m(C,E)=P_m(C)+\sum_{r=1}^{m}\pi_C(r-1)S_{m-r}(C_r,E),\qquad
 S_m(C,E)=[R_m(C,E)-R_m(E,C)]_+.                                  \tag{2}
$$
To see the second identity, compare two plans prescribing one run on each arm, taken in opposite orders, then optimizing. On fixed streams of observations the rewards and the continuation states agree when both failures are reached. If time runs out earlier each total is $m-1$ plus the indicator that the first run fills all $m$ slots with successes. Releasing the second run constraint adds the weighted sum in (2). Taking differences proves the identity, with $R_0=1$.

Equivalently
$$
 R_{m+1}(C,E)=(\mu C) R_m(C^+,E)+(1-\mu C) S_m(C^-,E).            \tag{3}
$$
Each $R_m$ is strictly positive by (2). Improving all future predictive means of $C$ increases $R_m(C,E)$ weakly and decreases $R_m(E,C)$ weakly, by simultaneous induction in (3). For the change in transition probability use
$$
                 R_m(C^+,E)\ge R_m(C^-,E)> S_m(C^-,E).
$$
One useful consequence of the ordinary gap recursion is that $S_m(C,E)=0$ if the mean after even $m-1$ successes on $C$ is at most $\mu E$. Indeed the positive part of $D_m(C,E)$ is bounded by the conditional expectation of the positive part after one pull on $C$ alone. Iterate until one pull is left.

## 3. What the first bad record would require

Proceed by strong induction on $N$. At $N=1$ the result is immediate. At each higher horizon it suffices to treat the common mean $p=x$, since lowering the second mean at fixed concentration gives a strict improvement. Identical priors give equality. Write
$$
 q=1-p,\quad e=1/q,\quad A=\operatorname{Beta}(sp,sq),\quad
 B=\operatorname{Beta}(tp,tq),\qquad s<t.
$$
We have $N\le4e$. At any shorter horizon we may use the induction hypothesis when the larger mean is at least $p$.

Call a record $c=(i,f)$ good if $i\ge ef$. This is equivalent to both of its posterior means being at least $p$. For good $c$, $\mu A^c\ge\mu B^c$, strictly for $i>ef$. With $h=N-|c|-|d|$, write
$$
          F(c,d)=R_h(A^c,B^d)-R_h(B^c,A^d).
$$
Suppose the first arm is not strictly better at the root, so $F(0,0)\le0$, using $0$ for the empty record. The failure on $B$ cannot leave $B^-$ strictly preferred to $A$, by the shorter result. Hence (3) implies $F((1,0),0)\le0$. At this new state, if $h=1$ we already have a contradiction by strict mean comparison. More generally, when $c$ is good, (3) gives
$$
\begin{split}
 F(c,d)\ \ge\ &(\mu A^c) F(c^+,d)\\
 &+(1-\mu A^c)\{S_{h-1}(A^{c^-},B^d)-S_{h-1}(B^{c^-},A^d)\}.
\end{split}                                                       \tag{4}
$$
Here $c^\pm$ incorporate one more observation. The omitted term is
$(\mu A^c-\mu B^c)(R_{h-1}((B^c)^+,A^d)-S_{h-1}((B^c)^-,A^d))$,
strictly positive for $i>ef$. Thus at the state reached by the first success, and thereafter whenever $F<0$, we must find a strictly negative term on the right. The first term lets us append a success to $c$. For the other term we must have
$$
                         S_{h-1}(B^{c^-},A^d)>0.                 \tag{5}
$$
By the positive-part formula (2), strict negativity of the difference of the two $S$'s forces $F(c^-,d)+F(d,c^-)<0$. We may append a failure to $c$ and, only at that point, either retain or exchange the order of the records so that $F<0$ persists. If both records stay good this descent must fail, as $F=0$ at horizon zero. A first bad record therefore occurs at a failure satisfying (5).

Rename the new, bad record $c=(i,f)$, the other record $d=(j,g)$ and the remaining horizon $h=N-i-j$. Then
$$
 i<ef,\quad i-1\ge e(f-1),\quad
 \mu B^c<p\le\mu A^d,\qquad S_h(B^c,A^d)>0 .                       \tag{6}
$$
In particular $h\ge1$. We must have $s+j>t+i$ by the shorter result. Also $sq+g>tq+f$. Otherwise $A^d$, having the larger concentration and no larger failure shape, would dominate $B^c$ after all common observations. Thus $g\ge f+1$.

The last observation of $d$ was a failure, since only a failure allows a change of records. At that step $B^d$ was strictly preferred to $A^{c_0}$ with a still good record $c_0$ of length at most $i$. Since $t+j>s+|c_0|$, the shorter result implies $j>eg$. Now $N>2ef$, so $f=1$. If $g\ge3$, then $h+i=N-j<e$, and even after $h-1$ more successes $B^c$ would have mean below $p$, contrary to (6). Hence $g=2$. Before the first failure on $c$ there could be no shift away from that record, so $c_0=0$. Put
$$
 u=N-j=i+h,\qquad Y=B^d,\qquad
 i<e,\qquad j>2e,\qquad u<2e,\qquad S_u(Y,A)>0 .                    \tag{7}
$$

After another failure on $B^c$ its total record length is at most $u<2e$, hence its mean is below $p$. Its failure shape is now larger than that of $A^d$. If its concentration is at least that of $A^d$, use the shorter theorem. If smaller, use coordinate dominance by $A^d$. Thus all the failure terms in (2) vanish for $B^c$ against $A^d$, and (6) implies
$$
                            P_h(B^c)>P_h(A^d).                    \tag{8}
$$
The remaining argument rules out the simultaneous demands (7) and (8).

## 4. A narrow interval for the two-failure record

Set
$$
 a=sq,\quad b=tq,\quad \gamma=b-a,\quad
 \alpha=1-i/e,\quad\beta=j/e-2,\quad
 U=u/e,\quad w=u-1,\quad L=w/e,\quad E=1/e.
$$
We have $a,b>0$, $\gamma,\alpha,\beta>0$, $U=L+E$ and $U+\beta\le2$. The failure shapes of $B^c,A^d,Y$ are respectively $b+1,a+2,b+2$. In particular $\gamma<1$. Comparing the factors in (8) at index $k$, for $0\le k<h$, the logarithm of their ratio is at most
$$
 \frac{(1-\gamma)k-e((a+2)\alpha+(b+1)\beta)}
      {(t+i+k)(s+j-a-2+k)}.
$$
This follows from $\log z\le z-1$. The denominators increase with $k$, so the weighted average of $k$ is at most $(h-1)/2$, by pairing $k$ with $h-1-k$. The sum must be positive. Using $(h-1)/e=L-1+\alpha$ we get
$$
 (1-\gamma)(L-1)>(2a+3+\gamma)\alpha+2(b+1)\beta .                \tag{9}
$$
In particular
$$
             L>1,\qquad \beta<\frac{L-1}{2(b+1)} .                \tag{10}
$$

We also have $e\ge4$. Indeed $h-1>4e\alpha+2e\beta=2j-4i$, hence $N\ge3(j-i)+2$. For $k=\lfloor e\rfloor$ and $v=e-k$ one has $i\le k$, $j\ge2k+\lfloor2v\rfloor+1$, so
$4e\ge N\ge3k+5+3\lfloor2v\rfloor$.
If $v<1/2$ this gives $4k+2>3k+5$, and otherwise $4k+4>3k+8$. Thus throughout the rest of the proof $E\le1/4$ and $p\ge3/4$.

## 5. Two estimates for zero failures

For $z>0$, let $Z_z$ have concentration $ez$ and failure shape $z$, with mean $p$. Write $Z_z(v)$ when $ev$ successes have been added to the first shape, allowing real $v\ge0$. Thus $A=Z_a$, $Y=Z_{b+2}(\beta)$.

For an integer $m\ge1$ set $V=m/e$. Logarithmic differentiation of (1) gives
$$
 -\frac{\partial}{\partial z}\log P_m(Z_z)=
 \sum_{k=0}^{m-1}\frac{k}{((e-1)z+k)(ez+k)}
 \ \ge\ \frac{V(V-E)}{2(z+V)^2}.                                 \tag{11}
$$
For the success shift,
$$
 \frac{\partial}{\partial v}\log P_m(Z_z(v))
 \le\frac{ez}{p}\sum_{k=0}^{m-1}\frac1{(ez+k)^2}
 \le \frac{V}{p(z+V)}\left(1+\frac Ez\right).                    \tag{12}
$$
The last sum is bounded by telescoping the differences of reciprocals, with the factor $1+1/(ez)$. Integrating (11) from $b$ to $b+2$, using $a\le b$, and applying (12) proves for $z\ge b+2$
$$
 \log\frac{P_m(A)}{P_m(Z_z(v))}
 \ge \frac{V(V-E)}{(b+V)(b+2+V)}
       -\frac{vV}{p(b+2+V)}\left(1+\frac E{b+2}\right).            \tag{13}
$$
For $m=u$, $v=\beta$, the ratio of the subtracted term to the first is at most
$$
 \frac{L-1}{2Lp}\frac{b+U}{b+1}\left(1+\frac E{b+2}\right)
 \le \frac{9(b+2)}{28(b+1)} .
$$
Here $L\le2-E$ implies $(L-1)/(Lp)\le1/(2-E)\le4/7$. We conclude
$$
 \log\frac{P_u(A)}{P_u(Y)}
 \ge \frac{UL}{(b+U)(b+2+U)}
            \left(1-\frac{9(b+2)}{28(b+1)}\right)>0.              \tag{14}
$$

## 6. Which failure positions can matter

In $R_u(Y,A)$ let $r$ be the position of the first failure with $1\le r<u$ and $m=u-r$. Set
$$
             v_r=\beta+r/e-1,\qquad Y_r=Z_{b+3}(v_r)
$$
where the displayed parameterization is used only if $v_r\ge0$. When $v_r\le0$, the mean of $Y_r$ is at most $p$, so the shorter theorem gives $S_m(Y_r,A)=0$. For $v_r>0$ one has $m\le e$. A further failure on $Y_r$ would make four failures in at most $N\le4e$ observations, giving mean at most $p$ and more concentration than $A$. Formula (2) therefore gives
$$
 S_m(Y_r,A)\le[P_m(Y_r)-P_m(A)]_+.                                \tag{15}
$$
For $r\le e$ and $v_r>0$ the right side must vanish as well. Indeed $0<v_r\le\beta$, $V=m/e\le1$, and
$$
 V-E=L-r/e\ge L-1>2(b+1)\beta .
$$
In (13), with $z=b+3$ and $v=v_r$, the ratio of the second term to the first is at most
$(b+V)(1+E/(b+2))/(2p(b+1))\le3/4$.
This gives $P_m(A)>P_m(Y_r)$ as claimed.

We now give two ways to finish, according to $b$.

## 7. A bound for $b\le4$

Write
$$
                  W=U-1+\beta,\qquad 0<W\le1 .
$$
For any $v_r>0$, the ratio $P_m(A)/P_m(Y_r)$ is at least $(p/\mu Y_r)^m$. Indeed $A$ has smaller concentration, so its predictive mean after $k$ successes is at least the one obtained by starting with mean $p$ and the concentration of $Y_r$. Dividing that last mean by the corresponding mean of $Y_r$ gives a ratio at least $p/\mu Y_r$. Hence
$$
 \frac{[P_m(Y_r)-P_m(A)]_+}{P_m(Y_r)}
 \le m(1-p/\mu Y_r)=\frac{m v_r}{e(b+2+\beta)+r-1-(b+2)} .
$$
Since $P_m(Y_r)\le P_m(Y^{[r]})$ and $P_r(Y)P_m(Y^{[r]})=P_u(Y)$, equations (1), (2) and (15) give
$$
\begin{split}
 \frac{R_u(Y,A)}{P_u(Y)}-1
 &\le\sum_{v_r>0}\frac{(b+2)m v_r}{(e(b+2+\beta)+r-1-(b+2))^2}\\
 &\le \frac{(b+2)W^3}{6p^2(b+3)^2}
 \ \le\ \frac{8(b+2)}{27(b+3)^2}\,W^3.                           \tag{16}
\end{split}
$$
Indeed the denominator before squaring exceeds $ep(b+3)$, and $v_r=W-m/e$. For any real $T\ge0$, $\sum_{1\le m\le T}m(T-m)\le T^3/6$. Writing $T=k+v$, $k=\lfloor T\rfloor$, six times the difference is $k(3v^2-3v+1)+v^3\ge0$.

Set $\rho=2(b+1)/(2b+3)$. By (10), $W\le(U-1)/\rho$. Thus $U\ge1+\rho W$ and $L\ge3/4+\rho W$. As $0<W\le1$, we have $UL\ge(1+\rho)(3/4+\rho) W^3$. Finally for $0\le b\le4$
$$
 \frac{(1+\rho)(3/4+\rho)}{(b+2)(b+4)}
       \left(1-\frac{9(b+2)}{28(b+1)}\right)
 >\frac{8(b+2)}{27(b+3)^2}.                                     \tag{17}
$$
After clearing positive denominators the required positive polynomial is
$$
 f(b)=27(4b+5)(14b+17)(19b+10)(b+3)^2
            -896(2b+3)^2(b+1)(b+2)^2(b+4).
$$
The coefficients of $(1+z)^6 f(4z/(1+z))$, in ascending order, are
$77526,2077752,19004398,79334272,157184146,127836744,18302634$.
This also settles the endpoint $b=4$ by its leading coefficient.
By (14), (16), (17), and $U\le2$, we obtain
$$
             R_u(Y,A)<P_u(A)\le R_u(A,Y),
$$
contradicting (7).

## 8. Pairing equal failure positions for $b\ge4$

Write
$$
  \rho_X=P_{u-1}(X)-P_u(X),\qquad C=u-\lfloor e\rfloor-1 .
$$
Thus $C\ge1$ by (10), and there are $C$ integers $e<r<u$. At each such $r$, put $m=u-r$, $k=r-1$. The posterior $A_r$ has mean at least $p$. Even after all possible successes following a failure on $Y$ in these $m$ pulls, its mean is at most $p$, since $j+m<3e$. Hence $R_m(Y,A_r)=P_m(Y)$ by the last observation of Section 2 applied to every term after a failure. Thus
$$
 S_m(A_r,Y)\ge [P_m(A_r)-P_m(Y)]_+ .
$$
The probability of $u-1$ successes and a single failure at position $r$ on arm $X$ equals $\rho_X$, independently of $r$, by exchangeability. With (15), this gives
$$
\begin{split}
 \pi_A(k)S_m(A_r,Y)&\ge [\rho_A-\pi_A(k)P_m(Y)]_+,\\
 \pi_Y(k)S_m(Y_r,A)&\le [\rho_Y-\pi_Y(k)P_m(A)]_+ .
\end{split}                                                       \tag{18}
$$

### 8.1. The mixed products

For $e<r<u$ we claim
$$
                     \pi_Y(k)P_m(A)\ge\pi_A(k)P_m(Y).             \tag{19}
$$
Put $\lambda=b+2-a$, $e'=e(1+\beta/\lambda)$ and $K=ae\beta/\lambda$. For $a\le z\le b+2$ take the prior $T_z$ with failure shape $z$ and concentration $n_z=e'z-K$. Its endpoints are $A,Y$, and $n_z\ge ez$. As $r>e$ and $u<2e$, $k\ge m$ by integrality. By (10), $K<e/4$, so $k>K$. Differentiate
$$
 \frac{d}{dz}\log \frac{\pi_{T_z}(k)}{P_m(T_z)}
 =\frac{k-K}{z(n_z+k)}
       -\sum_{\ell=m}^{k-1}
            \frac{\ell-K}{(n_z-z+\ell)(n_z+\ell)} .              \tag{20}
$$
Discard the nonpositive summands for an upper bound on the sum. Write $n=e'z$, $p'=1-1/e'$ and $M=k-K$. For $v=\ell-K>0$ each summand is at most $v/(p'(n+v)^2)$. The elementary inequality
$$
 \frac{v}{(n+v)^2}\le
 \frac{(v+1)^2}{2n(n+v+1)}-\frac{v^2}{2n(n+v)}
$$
holds for all $v\ge0$, since the numerator of the difference after clearing denominators is $n^2+n v^2+v^2(v+1)$. Telescoping on this possibly nonintegral grid bounds the sum by $M^2/(2p'n(n+M))$. Now $M\le k\le u-2<2(e-1)\le2(e'-1)$. Therefore this bound is no more than $M/(z(n+M))$, the first term of (20). Integration proves (19).

### 8.2. The remaining one-failure cost

We also have
$$
                   P_u(A)+C\rho_A\ge P_u(Y)+C\rho_Y.              \tag{21}
$$
To see this, set $J=C-1$, so that $0\le J\le w-e$, and
$$
       F(X)=P_u(X)+C\rho_X=P_w(X)\left(1+J\,\frac z{n+w}\right)
$$
for a prior of failure shape $z$ and concentration $n$. Along the fixed mean family $Z_z$, keeping both denominator factors in (11) gives
$$
\begin{split}
 -\frac{d}{dz}\log F(Z_z)
 &\ge\frac{L(L-E)}{2(pz+L)(z+L)}
            -\frac{Jw}{(ez+w)((e+J)z+w)}\\
 &\ge\frac{L(L-E)}{2(pz+L)(z+L)}
            -\frac{L-1}{(z+L)(z+1)}\\
 &=\frac{L(2-E-L)+z\{L(L-E)-2p(L-1)\}}
         {2(pz+L)(z+L)(z+1)} .
\end{split}                                                       \tag{22}
$$
The second inequality uses monotonicity of the correction in $J$, at the upper bound $J=e(L-1)$. The numerator's constant term is nonnegative, and $L(L-E)-2p(L-1)=L(L-1)+p(2-L)$. Hence the derivative bound is nonnegative for all $z$, and on $[b,b+2]$ it is at least
$$
                 \frac b{b+1}\frac{L(L-1)}{2(z+L)^2}.
$$
An increase of concentration at fixed failure shape only decreases the second factor in $F$. Using (12) with $m=w$, integration of (22) and then (10) gives
$$
\begin{split}
 \log\frac{F(A)}{F(Y)}
 &\ge \frac{b L(L-1)}{(b+1)(b+L)(b+2+L)}
 -\frac{\beta L}{p(b+2+L)}\left(1+\frac E{b+2}\right)
 \ \ge\ 0 .
\end{split}
$$
The last comparison uses
$$
         (b+L)\left(1+\frac E{b+2}\right)
         \le b+2\le2bp
$$
since $L\le2-E,\ b\ge4,\ p\ge3/4$. This proves (21).

### 8.3. Conclusion

In (18), (19) bounds the possible deficit for the first arm at each failure position by $[\rho_Y-\rho_A]_+$. Earlier positions contribute nothing on the $Y$ side by Section 6. Thus
$$
 R_u(A,Y)-R_u(Y,A)
 \ge P_u(A)-P_u(Y)-C[\rho_Y-\rho_A]_+\ge0
$$
by (14) and (21). This again contradicts (7), completing the induction. $\square$

## 9. Scope

This proof addresses [the finite-horizon problem](https://lefttosolve.com/p/finance-berry-two-armed-bandit) for the stated range of $N(1-x)$. A failure of the run argument at a larger horizon would not refute the original conjecture. Once $N>4e$, a first bad record may itself contain two failures, and the untouched-arm comparison in (7) no longer follows from the same count. Also the one-failure estimate (15) may acquire additional terms.

# An observed failure at any horizon

30 December 2026. A second result for the [beta-prior problem](README.md). The failure comparison below is unconditional. The last part gives a sufficient test for the full conjecture. **That test is open.**

## 1. Statement

Use $n+1$ total pulls for $G_n$. For positive real beta shapes $U=(a,b)$ and $V=(c,d)$ write $s=a+b$, $t=c+d$, $x=a/s$, $y=c/t$, and $U^+=(a+1,b)$, $U^-=(a,b+1)$. Write $J_n=[G_n]_+$ and $F_n=[-G_n]_+$.

**Theorem.** For every integer $n\ge0$,

$$
a-c\in\mathbb Z,\qquad b\le d
\quad\Longrightarrow\quad
G_{n+1}(U,V)>G_n(U^-,V). \tag{1}
$$

There is no ordering of $s,t$ or $x,y$ in (1). For example $U=(5/2,1/3)$ and $V=(1/2,2/3)$ satisfy the hypotheses with $s>t$. When $a-c\in\mathbb Z$ and $s\le t$, we always have $J_{n+1}(U,V)\ge J_n(U^-,V)$. Indeed if $b>d$ then $a<c$ and the latter positive part vanishes by coordinate ordering. See [Integral.lean](BerryB/Integral.lean), especially `descent` and `clipped`.

The model, exchange formula and coordinate ordering are as in [the main proof](PROOF.md). [Liuning Peng](https://github.com/Magicalliuning/math-research-supplements/blob/f344291a51ae1d0513a7f5e04bc4ae5740848955/increments/berry/failure.md) introduced the comparison with a known failure in this line of work and proved estimates under horizon-dependent bounds. The feature here is closure under the two possible unit changes of the success difference. This excludes the gap $0<a-c<1$ throughout the induction.

[Peng’s integral-offset theorem](https://github.com/Magicalliuning/math-research-supplements/tree/68c22c7b932dbc2bfd2d04ed7d3ccd76bc7cef1b/increments/berry/offset) was public before the integer result in this repository. It gives the non-strict signed comparison at every horizon for $s\le t$ and $c-a$ a nonnegative integer, with either ordering of $b,d$. The strict theorem here treats $b\le d$ and integer $c-a$ of either sign, with the two masses in either order. Neither full set of hypotheses contains the other. The [real-shape comparison](CONTACT.md) is a conditional induction lemma with a different factor.

## 2. A strict comparison

Put

$$
P_n(U,V)=xJ_n(U^+,V)+(1-x)J_n(U^-,V),\qquad
Q_n(U,V)=yF_n(U,V^+)+(1-y)F_n(U,V^-)=P_n(V,U).
$$

The exchange identity gives $G_{n+1}=P_n-Q_n$. A larger first success shape or a smaller first failure shape can only increase the gap. A change to the second arm has the opposite effect.

Compare two pairs $(U,V)$ and $(Z,V)$ at indices $m+1$ and $n+1$, with $Z$ of mean at least $x$. Suppose

$$
\begin{aligned}
G_m(U^+,V)&<G_n(Z^+,V),&J_m(U^-,V)&\le J_n(Z^-,V),\\
G_m(U,V^+)&<G_n(Z,V^+),&G_m(U,V^-)&\le G_n(Z,V^-).
\end{aligned}
$$

Then the gap for $(Z,V)$ at $n+1$ is strictly higher. Indeed the positive comparison on success is strict if $G_n(Z^+,V)>0$. Otherwise $G_m(U,V^+)\le G_m(U^+,V)<0$, so the negative part at a success of $V$ decreases strictly. Both successes have positive weight. The change in weights for the first arm favors its larger child. Applying this same observation inductively with $Z=U^+$ and $m=n$ shows $G_n(U^+,V)>G_n(U,V)$, starting with the means at index zero.

## 3. Proof of the theorem

If $a\ge c+1$ then $U$ dominates both children of $V$ in coordinates. Thus $Q_n(U,V)=0$, and $G_n(U^+,V)>G_n(U,V)\ge0$. Since $G_n(U^-,V)\le G_n(U,V)$, we have $P_n(U,V)>J_n(U^-,V)$. This proves (1) at every index in this case.

In the remaining case integrality gives $a\le c$ and hence $s\le t$. At $n=0$, Jensen's inequality for the positive part gives $P_0\ge J_0$. With $y^+,y^-$ the two means after observing $V$, we have

$$
Q_0-F_0=
\begin{cases}
y[y^+-x]_+ & (y\le x),\\
(1-y)[x-y^-]_+ & (y\ge x).
\end{cases}
$$

At fixed $t,x$ each branch is largest at $y=x$. Hence $Q_0-F_0\le x(1-x)/(t+1)<x/(s+1)$. This last quantity is the drop in the mean on observing a failure. Since $J_0-F_0=G_0$, the base case follows.

For the step from $n$ to $n+1$, use the strict comparison of Section 2 for $(U^-,V)$ versus $(U,V)$, at indices $n+1$ versus $n+2$. The needed strict inequalities at $U^+$ and $V^+$, and the weak one at $V^-$, follow from (1) at index $n$. The integer difference is shifted by $1,-1,0$ respectively, and the failure ordering persists. The two mixed children $U^{-+}$ and $U^{+-}$ agree. For $U^-$ itself the required inequality is

$$
J_n(U^{--},V)\le J_{n+1}(U^-,V).
$$

Apply induction if $b+1\le d$. Otherwise $a\le c$ and $b+1>d$, so both sides are zero by coordinate ordering. This completes the proof.

If $G_n(U^-,V)\ge0$, (1) implies the strict price bound $Q_n(U,V)<x(J_n(U^+,V)-J_n(U^-,V))$, also when the failure child is tied. In general (1) gives

$$
\min(P_n,Q_n)=P_n-J_{n+1}\le
x\big(J_n(U^+,V)-J_n(U^-,V)\big). \tag{2}
$$

Indeed $J_{n+1}\ge J_n(U^-,V)$.

## 4. A single success comparison would suffice

Let $A,C$ have the same mean $p$, with masses $s<t$ respectively. Let $Y=(C.a+i,C.b+j)$ be a posterior of $C$ after $i,j$ successes and failures respectively, where $i,j$ are nonnegative integers. Only consider records with $\mu Y\ge p$. The two random success rates being compared remain independent. The relation between their parameters is deterministic.

**Open test.** At every index $m\ge0$, suppose

* $(i,j)=(0,0)$ or both counts are positive,
* $p(i+j+m+1)>2$,
* $G_m(C,Y^+)<0<G_m(C^+,Y)$.

Does the following inequality always hold?

$$
J_m(A^+,Y)\ \ge\ J_m(C^+,Y)-J_m(C^-,Y). \tag{3}
$$

The reference pair $C,Y$ always satisfies (1). The difference of success shapes for the target pair $A,Y$ need not be an integer. In particular we cannot assume (1) for that pair.

**Conditional theorem.** If (3) holds under those hypotheses, Berry's beta-prior Conjecture B follows. See `OneWin` and `sufficient` in [Success.lean](BerryB/Success.lean).

To prove the implication, use induction to establish

$$
F_n(A,Y)\le F_n(C,Y) \tag{4}
$$

for every record of mean at least $p$ and $s\le t$. At each index this implies the full ordered-mean comparison at that index. Set $Y=C$ and use symmetry, then increase the first mean at fixed mass by coordinate ordering. The comparison (4) at index zero follows from equality of means.

Suppose (4) holds at $m$. Applying it at the two children of $Y$ gives $Q_m(A,Y)\le Q_m(C,Y)$. If a failure of $Y$ puts its mean below $p$, the corresponding negative part for $A$ is zero by the ordered-mean conclusion at $m$, since $Y^-$ has larger mass. Now suppose (4) fails at $m+1$. The masses are strictly ordered and

$$
p J_m(A^+,Y)\le P_m(A,Y)<
Q_m(C,Y)-F_{m+1}(C,Y)=\min(P_m(C,Y),Q_m(C,Y)).
$$

This implies $G_m(C,Y^+)<0<G_m(C^+,Y)$ by coordinate ordering. If $i=0$, the mean condition forces $j=0$. If $i\ge1$ and $j=0$, then $Y$ dominates $C^+$, which is impossible. For $p(i+j+m+1)\le2$, (4) already follows from the [two-success result](BerryB/Quantitative.lean). Use `loss_all` for a nonempty record and `uniform_two` and symmetry for the empty one. We are therefore in exactly the range of (3). But (2) bounds the rightmost minimum by $p$ times the right side of (3). This contradicts (3) and proves the implication.

The local test in [Minimum.lean](BerryB/Minimum.lean) is another sufficient condition. It only asks for the bound at a hypothetical violation $F_{m+1}(C,Y)<F_{m+1}(A,Y)$. The proof compares the same minimum directly to $P_m(A,Y)$, joins short intervals of concentration at a fixed horizon and allows a larger class of rivals. It does not use (1). Neither this test nor (3) is claimed to be necessary for the conjecture.

[Attribution and prior work](SOURCES.md) · [Verification](KERNEL.md)

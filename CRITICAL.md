# The two success updates at a possible reversal

This is an exact equivalence with the [open beta-prior conjecture](README.md). **The comparison below is open.** It refines Liuning Peng's [H3](https://github.com/lefttosolve2/open-math-agents/blob/314b7714337ee84a8fd99f899c45999ed5bbba4e/reductions/finance-berry-two-armed-bandit.R3.H2.R1.H2.R3.lean) by reducing its range and removing the failure term.

## Statement

Let $A,B$ have positive real beta shapes, equal means $p$ and masses $s<t$. Write $W$ and $D$ for a success and failure update. The index $h$ in $G_h$ counts the remaining pulls after the first choice. For every integer $m\ge0$, suppose

$$
 \begin{aligned}
 m+2+s-t&>2\lfloor1/p\rfloor+5,\\
 G_{m+1}(A,B)&\ge0,\qquad G_m(WA,WB)\ge0,\\
 G_{m+1}(DA,B)&<0,\qquad G_{m+1}(A,WB)<0.
 \end{aligned}
$$

The single comparison to prove is

$$
                  G_{m+1}(WB,A)\le G_{m+1}(WA,B). \tag{C}
$$

The four sign tests involve the original pair and three pairs of updated states. They contain no universal assumption about shorter instances. See `Critical` and `full_iff_critical` in [Critical.lean](BerryB/Critical.lean).

## Proof of equivalence

From $G_{m+1}(A,B)\ge0$ we have $G_{m+1}(WA,B)\ge0$ and $G_{m+1}(A,DB)\ge0$ by coordinate order. The strict signs at the two remaining children give the exact identity

$$
 G_{m+2}(A,B)=p\bigl(G_{m+1}(WA,B)-G_{m+1}(WB,A)\bigr).
$$

Thus the conjecture implies (C).

Conversely, assume (C) in its stated range and take a counterexample to the conjecture at the smallest index $n$. Lower the first mean to the second at fixed mass. Coordinate order preserves the negative sign. Equal masses would now give identical arms, so $s<t$. By [the shifted bound](SHIFT.md), $n+s-t>2\lfloor1/p\rfloor+5$, hence $n=m+2$ with $m\ge0$. Minimality gives both weak inequalities of the test, since $p_{WA}=p+(1-p)/(s+1)\ge p+(1-p)/(t+1)=p_{WB}$. If $G_{m+1}(A,WB)\ge0$, the opposing cost in the exchange formula is zero, a contradiction.

The strict inequality at $DA$, including exclusion of a tie, takes more work. With $F_h=[-G_h]_+$ we show

$$
                  s F_{m+2}(A,B)\le(s+2)F_{m+1}(DA,B). \tag{1}
$$

Use the quantities $H_j,L_j$ and identity (2) of [the failure proof](CONTACT.md). We have $A.a\le B.a$. All needed shorter cases hold by minimality. Thus $H_m(A,WB)\le0$ and $L_m(DA,B)\ge0$. Also $H_m(A,DB)\le0$ since $G_{m+1}(A,DB)\ge0$. Finally $G_m(WA,WB)\ge0$ implies $Q_m(WA,B)=0$. With $a=A.a$ the adjacent-count bound gives

$$
 \begin{aligned}
 (s+1)J_{m+1}(WA,B)
 &= (a+1)J_m(WWA,B)+(s-a)J_m(DWA,B)\\
 &\ge (s+2)J_m(DWA,B).
 \end{aligned}
$$

This is $L_m(WA,B)\ge0$. The identity yields $H_{m+1}(A,B)\le L_{m+1}(A,B)$, which implies $H_{m+1}(A,B)\le0$. This is precisely (1). Its left side is strictly positive in a counterexample, proving $G_{m+1}(DA,B)<0$. All hypotheses of (C) now hold. The exact identity at the start contradicts the negative gap.

The last step uses strong induction over all shorter cases. It never uses the conjecture at the horizon being proved. It does use (C), which remains to be established.

# Why a whole success matters in the indifference test

The [indifference test of TommyMaHaoKun](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture) uses one complete success. Can the same inequality hold uniformly for a smaller step? This changes the test. The answer for **every** fixed step strictly between zero and one is negative, already with two total pulls. The examples below satisfy the strict form of the original full-step inequality.

## Statement and example

Write $g(x,S,y,T)$ for $G_1$ with beta means $x,y$ and masses $S,T$. Suppose $0<x\le y<1$, $1<S\le T$, and $g(x,S,y,T)=0$. For $0\le z\le1$ let

$$
 u_z=x+\frac{z(1-x)}S,\qquad v_z=\frac{yT+z}{T+z},\qquad
 L_z=xg(u_z,S,y,T)+yg(x,S,v_z,T+z).
$$

The first update replaces an amount $z$ of neutral data by successes at fixed mass. The second adds an amount $z$ of successes. The coefficients in $L_z$ stay at their original values. Every updated mean lies in $(0,1)$.

**Theorem.** For any $0<z<1$ and any finite lower bound on $S$, there are such priors with $x<y$, $S<T$ and $S$ above the bound for which $L_z<0<L_1$.

This remains true if one requires **all four one-observation continuations at the initial tie to be strict**. In the formal statement these inequalities are $x<y^-$ and $y<x^+$. The other two comparisons follow from $x^-<x<y<y^+$.

As a separate small example, take $x=1/5,S=5,y=2/9,T=9$. The priors are $\operatorname{Beta}(1,4)$ and $\operatorname{Beta}(2,7)$. The two first choices tie exactly, yet

$$
                    L_{1/2}=-16/64125,\qquad L_1=23/3375.
$$

Here $y^-=x$. Keeping $x,S,y$ fixed and increasing the second mass to $91/10$ still gives an exact initial tie. Now the four continuations are strict, and the two values are $-277/2727000$ and $2393/340875$, respectively.

## Proof

Fix $z$ and choose $x=z(1-z)/4$. Choose $S$ above the required lower bound with $S>1$ and $x(1-z)S>4$. Set

$$
 T=\frac{(1+x)(S+1)}{1-x},\qquad y=x(1+1/T).
$$

Then $0<x<1/4$, $S<T$ and $x<y<1$. Write $x^+,x^-$ and $y^+,y^-$ for the usual updated means. Direct substitution gives

$$
 x^+=x+(1+x)/T,\qquad y^-=x,\qquad y^+=x+1/(T+1)<x^+.
$$

For any $0\le w\le1$ we have $x^-<y\le v_w\le y^+<x^+$ and the mean after adding $w$ successes and one failure to the second prior is at least $x$. Hence the two-pull exchange identity gives

$$
 g(x,S,v_w,T+w)=x(x^+-v_w)-(v_w-x)=-(1+x)(v_w-y).
$$

Here $x(x^+-y)=y-x$. At $w=0$ this proves the required tie.

Because $2x\le z(1-x)(1+x)$, even a failure at $u_z$ leaves mean at least $y$. Thus

$$
 g(u_z,S,y,T)=u_z-y-y[y^+-u_z]_+ .
$$

Using $[a]_+\ge a$ and $T(u_z-x)=z(1+x)(1+1/S)$ gives

$$
 T g(u_z,S,y,T)\le(1+y)z(1+x)(1+1/S)-2x.
$$

Also $yT=x(T+1)\ge x(T+z)$ and $(v_z-y)(T+z)=z(1-y)$. Combining the bounds,

$$
 \frac{T}{x}L_z\le z(1+x)\bigl(2y+(1+y)/S\bigr)-2x.
$$

Now $z(1+x)<1-3(1-z)/4$ and $2(y-x)+(1+y)/S<4/S<x(1-z)$. The right side is strictly smaller than $-x(1-z)/2$.

At $w=1$ the first updated mean $u_1$ exceeds $y^+$, so $g(u_1,S,y,T)=u_1-y$. Substitution gives

$$
 \frac{T}{x}L_1=x^2+(1+x)(y-x)+(1+x)/S>0.
$$

For the strict continuations, hold $x,S,y$ fixed and increase the second mass from $T$ to $U>T$. The mean after a failure on the second arm becomes $yU/(U+1)>x$. Both responses on that arm are then strictly above $x$. Their expected excess over $x$ is $y-x$, exactly the same as at $T$. Also $x^+>y$ and $x^-<y$ still hold, so the initial tie persists. For each fixed $z$ the function $U\mapsto L_z(x,S,y,U)$ is continuous at $T$ by the formulas for the posterior means and the maximum. The two strict signs persist for all $U$ sufficiently close to $T$ on the right.

This proves the claim. It rules out a proof that requires the displayed comparison at every intermediate fraction. It leaves the original test and Berry B intact. A fraction chosen separately for each pair is a different question.

## Verification

[Fractional.lean](BerryB/Fractional.lean) connects the scalar calculation to the original action values by `one_eq`. The theorem `every_fraction_arms` includes actual beta arms, the exact initial tie, strictness after one observation, both updates and both signs. The module imports only the shared [base](BerryB/Base.lean). Run `python3 -B tests/fractional.py` for the two small examples and 1,950 additional cases with exact fractions. The script compares Bellman recursion to the exchange calculation. These tests are separate from the proof for arbitrary real $z$.

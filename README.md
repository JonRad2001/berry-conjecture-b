# A shifted-horizon bound for Berry’s two-armed bandit

[![Check the proofs](https://github.com/JonRad2001/berry-conjecture-b/actions/workflows/check.yml/badge.svg)](https://github.com/JonRad2001/berry-conjecture-b/actions/workflows/check.yml)

**Partial solution to the [Weber / Open Math Agents beta-prior formulation](https://lefttosolve.com/p/finance-berry-two-armed-bandit).** A finite-horizon lower bound, a tie criterion, and a reduction to a comparison between two success updates. The extended proof works over arbitrary positive real shapes and uses no interval calculation. The unrestricted conjecture remains open here.

Choose between two Bernoulli arms with independent priors $A=\operatorname{Beta}(a,b)$ and $B=\operatorname{Beta}(c,d)$. Each pull gives a reward of zero or one and updates the prior of the chosen arm. Write $G_n$ for the gain in expected total reward from choosing $A$ first instead of $B$ first, optimizing every later choice. There are **$n+1$ pulls in total**.

## Additional paper proofs

A separate [collection of mathematical proofs and exact tests](analysis/README.md) treats the case of at most four expected failures with a shift for the mass difference, a linear lower bound on the larger concentration sufficient for first means bounded away from zero, the leading coefficient of the value difference, and the effect of an extra pull on the indifference threshold. These results have been checked on paper and in finite examples. They are outside the Lean audit below.

## Lean results

Let $s=a+b$, $t=c+d$, $x=a/s$ and $y=c/t$. All four shapes are arbitrary positive reals. If $s\le t$, $x\ge y$ and

$$
n+s-t\le2\lfloor 1/y\rfloor+5,
$$

then

$$
G_n(A,B)\ \ge
\left(\prod_{i=0}^{n-1}\frac{a+i}{s+i}\right)
\left(\frac{a+n}{s+n}-\frac{c+n}{t+n}\right)
\ \ge\ 0 .
$$

The first factor is the probability of $n$ successes in a row on $A$. The second compares the two posterior means if each arm were separately given that record. A tie between the **two actions** occurs exactly when $x=y$ and either $n=0$ or $s=t$. Equality with the lower bound is a different question.

The difference $t-s$ in prior masses adds directly to the permitted number of pulls. For example $s=2$, $t=5$ and $x=y=1/2$ give a guarantee through **13 pulls**. At 13 pulls the first-action gain is $3335383/38928384$ and its lower bound is $9/1547$. The [earlier proof](PROOF.md) covered $ny\le2$, which here means just five pulls. Other results also cover parts of this range. See the [overlap with earlier work](SOURCES.md#shifted-horizons-and-matched-records).

For example, with $A=\operatorname{Beta}(1,4)$ and $B=\operatorname{Beta}(2,8)$, eleven pulls lie on the older boundary $ny=2$. With all eleven pulls available the gain is $18173/762300$ and the guaranteed minimum is $2/15015$. With two pulls and $A=\operatorname{Beta}(1,1)$, $B=\operatorname{Beta}(2,2)$, the gain and the bound are both $1/30$.

## A failure at any horizon

For $a-c\in\mathbb Z$ and $b\le d$, we have $G_{n+1}(A,B)>G_n(A^-,B)$ at every $n\ge0$. Here $A^-=(a,b+1)$. The inequality is strict even when observing that failure would produce a tie. The prior masses may be in either order. The [proof and a sufficient test](FAILURE.md) explain why this applies in particular to two independent arms whose priors arise from a common beta prior by updating one of them.

## What remains

At equal means and strictly ordered masses it suffices to check a first possible reversal beyond the shifted bound. The [remaining comparison](CRITICAL.md) involves only two success updates. Its local conditions include a **strictly** negative gap at the first arm’s failure child. `full_iff_critical` proves that this test alone is equivalent to Berry B. It does not prove the test.

The library also proves H2 in [Liuning Peng’s PR 408779](https://github.com/lefttosolve2/open-math-agents/pull/408779) as a [separate corollary](SHIFT.md#corollary-for-the-isolated-success-comparison). H3 is the earlier equivalent condition, called `Late` in [BerryB.lean](BerryB.lean). A different sufficient condition is the [success comparison (3)](FAILURE.md#4-a-single-success-comparison-would-suffice). That comparison also remains open.

At two pulls, replacing a whole success by **any fixed fraction** in the [indifference test](FRACTIONAL.md) fails in some instances, even when each one-observation continuation is strict. The original whole-success test remains open for general horizons.

| Statement | File and theorem |
| --- | --- |
| Extended optimal first choice | [ShiftCoupling.lean](BerryB/ShiftCoupling.lean) · `BerryUniform.Shift.extended` |
| Extended quantitative estimate and ties | [ShiftBonus.lean](BerryB/ShiftBonus.lean) · `BerryUniform.Shift.gap_lower`, `tie_iff` |
| Corollary for Peng’s H2 | [Payment.lean](BerryB/Payment.lean) · `BerryUniform.Shift.payment` |
| Failure with general real shapes under shorter cases | [Contact.lean](BerryB/Contact.lean) · `BerryUniform.Contact.descent` |
| Equivalence with the narrower success test | [Critical.lean](BerryB/Critical.lean) · `BerryUniform.full_iff_critical` |
| Optimal first choice for $ny\le2$ | [UniformTwo.lean](UniformTwo.lean) · `BerryUniform.uniform_two` |
| Product lower bound | [Quantitative.lean](BerryB/Quantitative.lean) · `BerryUniform.gap_lower` |
| Ties between actions | [Quantitative.lean](BerryB/Quantitative.lean) · `BerryUniform.tie_iff` |
| Equivalence with the remaining comparison | [BerryB.lean](BerryB.lean) · `BerryUniform.full_iff_late` |
| Strict effect of a known failure | [Integral.lean](BerryB/Integral.lean) · `BerryUniform.Integral.descent` |
| Reduction to a comparison after a success | [Success.lean](BerryB/Success.lean) · `BerryUniform.Integral.sufficient` |
| Fractional steps at indifference | [Fractional.lean](BerryB/Fractional.lean) · `BerryUniform.Fractional.every_fraction_arms` |

[Shifted bound](SHIFT.md) · [Failure lemma](CONTACT.md) · [Remaining test](CRITICAL.md) · [Two-success proof](PROOF.md) · [Verification details](KERNEL.md) · [Prior work and attribution](SOURCES.md)

## Reproduction

Use Lean 4.33.1 through Elan and Python 3.10 or later. Run from this directory.

```sh
lake exe cache get
lake build
python3 -B tests/audit.py
python3 -B tests/examples.py
python3 -B tests/records.py
python3 -B tests/shifted.py
python3 -B tests/critical.py
python3 -B tests/fractional.py
python3 -B tests/certificate.py
```

The audit replays the modules with `leanchecker` and checks the axioms of 48 declarations. The six numerical tests use Python’s standard library. The separate optional command `python3 -B tests/sources.py` downloads three pinned public Lean texts to compare the definitions and the reduction. Details and limits are in [KERNEL.md](KERNEL.md).

## Authorship

Jonathan Radeck ([@JonRad2001](https://github.com/JonRad2001)) selected the project, directed the work and authorized publication. OpenAI Codex developed the mathematical arguments, Lean formalization and tests. Additional AI work included Claude’s review of the earlier argument and independent Codex checks. See [the credits](SOURCES.md) for the existing results and source files used. The Lean files are machine-checked contributions with AI assistance. The additional papers have a separate verification scope. No journal peer review or prize is claimed.

[Apache License 2.0](LICENSE).

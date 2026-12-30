# Two expected successes in Berry’s two-armed bandit

[![Check the proofs](https://github.com/JonRad2001/berry-conjecture-b/actions/workflows/check.yml/badge.svg)](https://github.com/JonRad2001/berry-conjecture-b/actions/workflows/check.yml)

**Partial solution to the [Weber / Open Math Agents beta-prior formulation](https://lefttosolve.com/p/finance-berry-two-armed-bandit).** A finite-horizon lower bound, an exact criterion for a tie, and a reduction to a single remaining comparison. These are proved in Lean. A second proof now treats an observed failure at every horizon when the success shapes differ by an integer and the first failure shape is no larger. The unrestricted comparison remains open here.

Choose between two Bernoulli arms with independent priors $A=\operatorname{Beta}(a,b)$ and $B=\operatorname{Beta}(c,d)$. Each pull gives a reward of zero or one and updates the prior of the chosen arm. Write $G_n$ for the gain in expected total reward from choosing $A$ first instead of $B$ first, optimizing every later choice. There are **$n+1$ pulls in total**.

## Result

Let $s=a+b$, $t=c+d$, $x=a/s$ and $y=c/t$. All four shapes are arbitrary positive reals. If $s\le t$, $x\ge y$ and $ny\le 2$, then

$$
G_n(A,B)\ \ge
\left(\prod_{i=0}^{n-1}\frac{a+i}{s+i}\right)
\left(\frac{a+n}{s+n}-\frac{c+n}{t+n}\right)
\ \ge\ 0 .
$$

The first factor is the probability of $n$ successes in a row on $A$. The second compares the two posterior means if each arm were separately given that record. A tie between the **two actions** occurs exactly when $x=y$ and either $n=0$ or $s=t$. Equality with the lower bound is a different question.

For example, with $A=\operatorname{Beta}(1,4)$ and $B=\operatorname{Beta}(2,8)$, the result covers eleven pulls, including the boundary $ny=2$. With all eleven pulls available the gain is $18173/762300$ and the guaranteed minimum is $2/15015$. With two pulls and $A=\operatorname{Beta}(1,1)$, $B=\operatorname{Beta}(2,2)$, the gain and the bound are both $1/30$.

## A failure at any horizon

For $a-c\in\mathbb Z$ and $b\le d$, we have $G_{n+1}(A,B)>G_n(A^-,B)$ at every $n\ge0$. Here $A^-=(a,b+1)$. The inequality is strict even when observing that failure would produce a tie. The prior masses may be in either order. The [proof and a sufficient test](FAILURE.md) explain why this applies in particular to two independent arms whose priors arise from a common beta prior by updating one of them.

## What remains

At equal means and strictly ordered masses it suffices to check a first possible reversal above $ny=2$. The exact comparison is `Late` in [BerryB.lean](BerryB.lean). It is Liuning Peng’s H3 from [PR 408779](https://github.com/lefttosolve2/open-math-agents/pull/408779). The result here proves the entire lower region directly and establishes that **H3 alone is equivalent to the full beta-prior conjecture**. It does not assume or prove H3. A different sufficient condition is the [success comparison (3)](FAILURE.md#4-a-single-success-comparison-would-suffice). That comparison also remains open.

| Statement | File and theorem |
| --- | --- |
| Optimal first choice for $ny\le2$ | [UniformTwo.lean](UniformTwo.lean) · `BerryUniform.uniform_two` |
| Product lower bound | [Quantitative.lean](BerryB/Quantitative.lean) · `BerryUniform.gap_lower` |
| Ties between actions | [Quantitative.lean](BerryB/Quantitative.lean) · `BerryUniform.tie_iff` |
| Equivalence with the remaining comparison | [BerryB.lean](BerryB.lean) · `BerryUniform.full_iff_late` |
| Strict effect of a known failure | [Integral.lean](BerryB/Integral.lean) · `BerryUniform.Integral.descent` |
| Reduction to a comparison after a success | [Success.lean](BerryB/Success.lean) · `BerryUniform.Integral.sufficient` |

[Mathematical proof](PROOF.md) · [Verification details](KERNEL.md) · [Prior work and attribution](SOURCES.md)

## Reproduction

Use Lean 4.33.1 through Elan and Python 3.10 or later. Run from this directory.

```sh
lake exe cache get
lake build
python3 -B tests/audit.py
python3 -B tests/examples.py
python3 -B tests/records.py
python3 -B tests/certificate.py
```

The audit replays the modules with `leanchecker` and checks the axioms of nineteen declarations. The three numerical tests use Python’s standard library. The separate optional command `python3 -B tests/sources.py` downloads three pinned public Lean texts to compare the definitions and the reduction. Details and limits are in [KERNEL.md](KERNEL.md).

## Authorship

Jonathan Radeck ([@JonRad2001](https://github.com/JonRad2001)) selected the project, directed the work and authorized publication. OpenAI Codex developed the mathematical arguments, Lean formalization and tests. Additional AI work included Claude’s review of the earlier argument and independent Codex checks. See [the credits](SOURCES.md) for the existing results and source files used. This is a machine-checked research contribution with AI assistance. No journal peer review or prize is claimed.

[Apache License 2.0](LICENSE).

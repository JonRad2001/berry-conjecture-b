# Two large-parameter bounds and the size of the first-choice advantage

**Paper proofs, 30 December 2026.** The arguments in this directory use ordinary mathematics. They have been checked by separate AI reviewers and finite calculations. The [Lean development](../README.md) verifies different results. The unrestricted conjecture remains open here.

Consider the [finite-horizon problem](https://lefttosolve.com/p/finance-berry-two-armed-bandit) with independent beta priors of positive shapes. Let $s\le t$ be their concentrations and $x\ge y$ their means. Write $G_n$ for the gain in expected total reward from choosing the first arm instead of the second, optimizing every later choice. There are $N=n+1$ pulls including the first choice.

## Two sufficient conditions

Either condition suffices on its own.

1. Choose any $p\in[y,x]$. The [shifted failure bound](HoheMittel.md) proves the conjecture if
   $$ n(1-p)\le4+\lfloor(1-p)(t-s)\rfloor . $$
   The proof builds on [Four expected failures](FourFailures.md). For example, with priors $\mathrm{Beta}(9,1)$ and $\mathrm{Beta}(54,6)$ it covers 91 pulls including the first. [Two exact integer recurrences](boundary.py) give the same advantage of about $0.029040996$ at that boundary.
2. For every $0<\kappa\le1/2$ there exists a finite $C_\kappa$ such that if $[y,x]$ meets $[\kappa,1-\kappa]$, the [linear bound](Linear.md) proves the conjecture when
   $$ t\ge C_\kappa n . $$
   No numerical value of $C_\kappa$ is claimed. In particular the result allows $t-s$ to be arbitrarily small. The proof combines a moving comparison boundary, a stationary correction from a random walk, and control of the two ends of an interval of active states. The supporting arguments are in [Hilfssätze](Hilfssaetze.md), [Leiter](Leiter.md), [Wärme](Waerme.md) and [Konvergenz](Konvergenz.md). We also use the exchange identity from [FesterHorizont §2](FesterHorizont.md) and the elementary ratio calculation in [Profil §6](Profil.md). Neither calculation uses the linear bound.

In both results the gain is strictly positive when $s<t$ and $n\ge1$. With identical priors it is zero by symmetry.

## How large is the difference?

The three papers below concern equal initial means $p$ and a positive concentration gap $\tau=t-s$. The definitions of the first-passage coefficients and their normalizations are given in each paper.

* [Fixed number of pulls](FesterHorizont.md). For every fixed $p,n$ we obtain the full leading coefficient of $G_n/(1/s-1/t)$ for $\tau$ up to a sufficiently small fixed fraction of $t$, with an additive $O_n(1/t)$ error. If $p=1/2$ and there are four pulls, the coefficient is $7/16+(1-2/\tau)_+/16$. This explains the different values in the sharpness example of [Popawala, Step 25](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/aa2359eb77098d6e927df427e6f201503f664d49/PROOF.md). The paper also gives an exact one-dimensional convolution in this regime. It can be read independently of the linear bound.
* [Growing number of pulls](Profil.md). As $n\to\infty$ with $(n+\tau)/t\to0$, for each fixed $p$, the relative asymptotic formula is
  $$ G_n\sim \frac{\sqrt{p(1-p)}}{t} C_p\!\left(\sqrt{2n/\pi}\,\tau/t\right)D_p(\tau). $$
  $C_p$ comes from the stationary walk. $D_p$ accounts for returns to zero and is identically one for irrational $p$. No lower bound on $\tau$ is needed.
* [Changing the common mean](Mittelgrenze.md). Keep the same mass assumptions and let $\sqrt n\,\tau/t\to0$. For common means converging to $1/2$, the set of attainable limits of $G_n/(\sqrt n(1/s-1/t))$ is exactly $[\sqrt{2/\pi}/4,\sqrt{2/\pi}]$. The paper gives the interval at any limiting mean inside $(0,1)$, including its collapse to one point at irrational means.

The detailed proofs are in German, except for the preliminary four-failure paper. The formulas use $\mathbb E[Z\,;E]$ for $\mathbb E[Z\mathbf1_E]$. The index of $D_N$ in the two papers on failures counts **all** pulls.

## Dependencies and verification

The older results and sources are listed in [SOURCES.md](../SOURCES.md). The treatment of the linear regime is motivated by [Rishi Popawala's Steps 24 to 28](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/aa2359eb77098d6e927df427e6f201503f664d49/PROOF.md). The failure count uses [Liuning Peng's run scores](https://github.com/Magicalliuning/math-research-supplements/blob/f344291a51ae1d0513a7f5e04bc4ae5740848955/increments/berry/runs.md), Popawala's Step 15 and the posterior comparisons credited in the proof. None of these arguments assumes an unverified new theorem about $L$-functions or a result from the OpenAI mathematics collection.

Run the eight Python files here with Python 3.10 or later using its standard library. The following command runs all eight from the repository root.

```sh
for f in analysis/*.py; do python3 -B "$f" || exit 1; done
```

The tests cover finite identities and examples. In particular [profil.py](profil.py) compares a direct expansion of optimal total reward with the return-time formula at 494 parameter choices, and checks 240 rational finite cases against the convolution. Computation alone does not establish a uniform asymptotic bound.

Jonathan Radeck ([@JonRad2001](https://github.com/JonRad2001)) selected and directed the project. OpenAI Codex developed the mathematical arguments, wrote the proofs and implemented the tests. Other Codex sessions checked the arguments. Claude reviewed earlier stages of the analysis. There is no claim of external peer review or priority.

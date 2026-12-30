# Two large-parameter bounds and the size of the first-choice advantage

**Paper proofs, 30 December 2026.** The arguments in this directory use ordinary mathematics. They have been checked by separate AI reviewers and finite calculations. The [Lean development](../README.md) verifies different results. The unrestricted conjecture remains open here.

Consider the [finite-horizon problem](https://lefttosolve.com/p/finance-berry-two-armed-bandit) with independent beta priors of positive shapes. Let $s\le t$ be their concentrations and $x\ge y$ their means. Write $G_n$ for the gain in expected total reward from choosing the first arm instead of the second, optimizing every later choice. There are $N=n+1$ pulls including the first choice.

## Two sufficient conditions

Either condition suffices on its own.

1. Choose any $p\in[y,x]$. The [shifted failure bound](HoheMittel.md) proves the conjecture if
   $$ n(1-p)\le4+\lfloor(1-p)(t-s)\rfloor . $$
   The proof builds on [Four expected failures](FourFailures.md). For example, with priors $\mathrm{Beta}(9,1)$ and $\mathrm{Beta}(54,6)$ it covers 91 pulls including the first. [Two exact integer recurrences](boundary.py) give the same advantage of about $0.029040996$ at that boundary.
2. The [uniform linear bound](NiedrigLinear.md) gives an absolute constant $C$ such that the conjecture holds whenever
   $$ t\ge C n . $$
   A single $C$ works for all $0<y\le x<1$. The argument establishes existence and gives no numerical value for $C$. The result allows $t-s$ to be arbitrarily small. For means in a compact subinterval of $(0,1)$ the [linear bound](Linear.md) uses a moving comparison boundary, a stationary correction from a random walk, and control of the two ends of an interval of active states. The supporting arguments are in [Hilfssätze](Hilfssaetze.md), [Leiter](Leiter.md), [Wärme](Waerme.md) and [Konvergenz](Konvergenz.md). We also use the exchange identity from [FesterHorizont §2](FesterHorizont.md) and the elementary ratio calculation in [Profil §6](Profil.md). Neither calculation uses the linear bound. The [extension to means tending to one](HochLinear.md) groups observations into runs ending in a failure. It uses [geometric waiting times](HochLeiter.md) and [bounds on paths at the ends of the interval](HochWege.md). For means tending to zero the [final step](NiedrigLinear.md) uses [rare-success estimates](NiedrigLeiter.md) and [a change of measure at the ends of the interval](NiedrigWege.md). It controls the contribution of the first and second successes even when their positions are determined by the observed history.

In both results the gain is strictly positive when $s<t$ and $n\ge1$. With identical priors it is zero by symmetry.

## When does an extra pull change the choice?

Here we let the second mean vary on the **whole** interval $(0,1)$, including values above $x$. Write $y_n$ for the second mean at which the two starts are equally good with $n+1$ total pulls. In general $y_n$ may decrease, as [Popawala's example](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/aa2359eb77098d6e927df427e6f201503f664d49/PROOF.md) shows.

For any fixed $p\in(0,1)$ and fixed $n$, [Schwelle](Schwelle.md) proves
$$ y_{n+1}-y_n \ge c_{p,n}(t-s)/t^2>0 $$
for $s<t$ and $(1+t-s)/t+x-p$ sufficiently small with $x\ge p$. This includes arbitrarily small positive $t-s$. If $jp$ is not an integer for $1\le j\le n+1$, one can instead allow $x$ on either side of $p$ using $|x-p|$. The paper gives the leading term by a finite minimum over possible stopping decisions on returns to zero. This argument does not give a single threshold valid for all $n$.

[One more pull](OneMorePull.md) proves a different comparison for all horizons and concentrations. Assume $s<t$ and $x\le y$. If starting with the first arm is optimal at $m$ **total** pulls and $m(1-x)\le1$, it is strictly optimal at $m+1$ total pulls. The proof also allows the initial comparison at $m$ pulls to use a higher first concentration anywhere in $(s,t]$, keeping the first mean fixed.

## How large is the difference?

The three papers below concern equal initial means $p$ and a positive concentration gap $\tau=t-s$. The definitions of the first-passage coefficients and their normalizations are given in each paper.

* [Fixed number of pulls](FesterHorizont.md). For every fixed $p\in(0,1)$ and integer $n\ge1$ we obtain the full leading coefficient of $G_n/(1/s-1/t)$ for $\tau$ up to a sufficiently small fixed fraction of $t$, with an additive $O_n(1/t)$ error. If $p=1/2$ and there are four pulls, the coefficient is $7/16+(1-2/\tau)_+/16$. This explains the different values in the sharpness example of [Popawala, Step 25](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/aa2359eb77098d6e927df427e6f201503f664d49/PROOF.md). The paper also gives an exact one-dimensional convolution in this regime. It can be read independently of the linear bound.
* [Growing number of pulls](Profil.md). As $n\to\infty$ with $(n+\tau)/t\to0$, for each fixed $p$, the relative asymptotic formula is
  $$ G_n\sim \frac{\sqrt{p(1-p)}}{t} C_p\!\left(\sqrt{2n/\pi}\,\tau/t\right)D_p(\tau). $$
  $C_p$ comes from the stationary walk. $D_p$ accounts for returns to zero and is identically one for irrational $p$. No lower bound on $\tau$ is needed.
* [Changing the common mean](Mittelgrenze.md). Keep the same mass assumptions and let $\sqrt n\,\tau/t\to0$. For common means converging to $1/2$, the set of attainable limits of $G_n/(\sqrt n(1/s-1/t))$ is exactly $[\sqrt{2/\pi}/4,\sqrt{2/\pi}]$. The paper gives the interval at any limiting mean inside $(0,1)$, including its collapse to one point at irrational means.

The detailed proofs are in German, except for the preliminary four-failure paper and the one-pull comparison. The formulas use $\mathbb E[Z\,;E]$ for $\mathbb E[Z\mathbf1_E]$. The index of $D_N$ in the two papers on failures counts **all** pulls.

## Dependencies and verification

The older results and sources are listed in [SOURCES.md](../SOURCES.md). The treatment of the linear regime is motivated by [Rishi Popawala's Steps 24 to 28](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/aa2359eb77098d6e927df427e6f201503f664d49/PROOF.md). The failure count uses [Liuning Peng's run scores](https://github.com/Magicalliuning/math-research-supplements/blob/f344291a51ae1d0513a7f5e04bc4ae5740848955/increments/berry/runs.md), Popawala's Step 15 and the posterior comparisons credited in the proof. None of these arguments assumes an unverified new theorem about $L$-functions or a result from the OpenAI mathematics collection.

Run the Python tests with Python 3.10 or later using its standard library. The following command runs all the scripts from the repository root.

```sh
for f in analysis/*.py; do python3 -B "$f" || exit 1; done
```

The tests cover finite identities and examples. In particular [profil.py](profil.py) compares a direct expansion of optimal total reward with the return-time formula at 494 parameter choices, and checks 240 rational finite cases against the convolution. [wechsel.py](wechsel.py) includes an independent expansion at 616 parameter choices, 1,568 exact roots, and 294 checks with finite concentrations. [laufzeiten.py](laufzeiten.py) checks run-length identities and the coefficients of the approximation for rare failures. [niedrig.py](niedrig.py) checks the active paths for 6,144 pairs of words and tests the change of measure and the homogeneous recurrence. The [one-pull certificate](horizon_certificate.py) verifies the signs of 2,260 integer coefficients. Computation alone does not establish a uniform asymptotic bound.

Jonathan Radeck ([@JonRad2001](https://github.com/JonRad2001)) selected and directed the project. OpenAI Codex developed the mathematical arguments, wrote the proofs and implemented the tests. Other Codex sessions checked the arguments. Claude reviewed earlier stages of the analysis. There is no claim of external peer review or priority.

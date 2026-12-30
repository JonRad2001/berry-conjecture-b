# Sources, scope and credit

## Target

The target is the independent beta-prior, undiscounted finite-horizon problem on [Richard Weber’s list](https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html) and in [Open Math Agents](https://lefttosolve.com/p/finance-berry-two-armed-bandit). Donald A. Berry’s [A Bernoulli Two-Armed Bandit (1972)](https://doi.org/10.1214/aoms/1177692553) is the historical source. [Zhang and Wu (2023), Section 3](https://www.mdpi.com/2227-7390/11/3/733#sec3-mathematics-11-00733) also discuss a more general formulation using a common base measure. Here the four positive beta parameters are unrestricted apart from the stated inequalities. The claim does not extend to an arbitrary base measure.

In comparing the literature, the [1975 paper by Joshi](https://doi.org/10.1214/aos/1176343007) has to be read together with [the published correction](https://doi.org/10.1214/aos/1176349670). Results for a known arm, discounted rewards or infinitely many arms require different hypotheses.

## Source files

The definitions and the short-horizon theorem are adapted from [Open Math Agents, revision 0da71993](https://github.com/lefttosolve2/open-math-agents/tree/0da719936bfebac71be30b726121552f7dc031c0), under the Apache 2.0 license. Original credits are preserved.

* [Statement by @nlhoahiep](https://github.com/lefttosolve2/open-math-agents/blob/0da719936bfebac71be30b726121552f7dc031c0/statements/finance-berry-two-armed-bandit.lean). [Local copy](OMAStatements/S_finance_berry_two_armed_bandit.lean) keeps the reward and action definitions. The open theorem is instead named `ConjectureB` and defined as a proposition. Its placeholder proof has been removed.
* [R3 by @JasonZhu314](https://github.com/lefttosolve2/open-math-agents/blob/0da719936bfebac71be30b726121552f7dc031c0/reductions/finance-berry-two-armed-bandit.R3.lean), using work by @TommyMaHaoKun. [Local copy](OMAReductions/R_finance_berry_two_armed_bandit_R3.lean) ends after `finite_range`. It supplies the exchange identity, monotonicity and the case $s+n\le t+4$. The final conditional reduction is omitted. The cutoff is the one used in the proof. See also [PR 402888](https://github.com/lefttosolve2/open-math-agents/pull/402888) on a larger range.
* [Liuning Peng, PR 408779, revision 314b7714](https://github.com/lefttosolve2/open-math-agents/blob/314b7714337ee84a8fd99f899c45999ed5bbba4e/reductions/finance-berry-two-armed-bandit.R3.H2.R1.H2.R3.lean). `Late` in [BerryB.lean](BerryB.lean) is the text of H3 with the definition name changed. Its role in a conditional reduction and the formulation are due to Peng. The argument here eliminates the entire lower region directly. It does not derive the auxiliary contact statements separately.

[tests/sources.py](tests/sources.py) checks SHA-256 digests of these pinned files and reproduces the edits, including the added attribution comments. The test only reads the downloaded text.

## Earlier and overlapping work

* [PythonProgrammer77](https://gist.github.com/PythonProgrammer77/6cece5a7d8e8d04f57fcdd5776b454e4) and [Liuning Peng](https://github.com/Magicalliuning/math-research-supplements/tree/main/increments/berry/rare8) studied smaller bounds on $ny$. [PR 405248](https://github.com/lefttosolve2/open-math-agents/pull/405248) is the earlier proof for $ny\le1$ submitted under @JonRad2001. Its OMA certificate concerns that step alone.
* [Peng’s two-success result](https://github.com/Magicalliuning/math-research-supplements/tree/cc33c5d25e261819a83b18fe7b35646cf968e40c/increments/berry/two_successes) covers part of $ny\le2$ under extra conditions. See also [his later contact argument](https://github.com/Magicalliuning/math-research-supplements/tree/aed2f53c3cffe3fc5e8540b96f0b0bb8c38a1698/increments/berry/contacts). The result here covers all of $ny\le2$, including unequal means, without those additional conditions.
* [JasonZhu314, OMA board note 3251559](https://lefttosolve.com/api/desk/board?problem=finance-berry-two-armed-bandit&since=3251558) already follows all-success paths in an asymptotic comparison at equal means. The coefficient $n(1-p)p^n$ also arises by dividing the lower bound here by $1/s-1/t$ for $s<t$ and taking both masses to infinity at fixed $n,p$. Our product bound applies at finite masses, in the stated region.
* Further approaches include [TommyMaHaoKun’s posterior comparisons](https://github.com/TommyMaHaoKun/Quod-Erat-Demonstrandum-ex-Machina/tree/bf5dc86a8bad289c1ca86c504cbbdbe95994c94b/indifference-test-for-berrys-bandit-conjecture/crossing), [Rishi Popawala’s proof attempt](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/787933ceaec99e654b41e8f249cf93c6b4f5fb3b/PROOF.md) and [Peng’s run scores](https://github.com/Magicalliuning/math-research-supplements/blob/f344291a51ae1d0513a7f5e04bc4ae5740848955/increments/berry/runs.md). Their unresolved comparisons are not assumptions in these proofs.

## Known failure

[Liuning Peng’s failure comparison](https://github.com/Magicalliuning/math-research-supplements/blob/f344291a51ae1d0513a7f5e04bc4ae5740848955/increments/berry/failure.md) supplies the four-child comparison method, base estimate and earlier sufficient ranges. The strict comparison with an extra success is also related to [Popawala’s step 4](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/aa2359eb77098d6e927df427e6f201503f664d49/PROOF.md). Our [failure note](FAILURE.md) uses invariance of an integer difference to obtain a strict comparison at every horizon. The new sufficient test only uses the comparison for a reference prior versus its own posteriors. The test itself is unproved.

## Contribution and limitations

The specific contributions documented here are the uniform two-success proof with a certified scalar inequality, the finite product bound and tie criterion, the unconditional equivalence with Peng’s remaining comparison, and the known-failure result and sufficient test above. The proof of the lower region was developed on 29 December 2026 and the quantitative statement and equivalence on 30 December 2026. Project direction and publication are by Jonathan Radeck. Mathematical and software work was carried out by AI agents, principally OpenAI Codex. The project involved earlier Claude feedback and separate Codex review of the statements and proof. This attribution makes no claim that a person independently derived or verified each calculation.

Relevant sources checked include the OMA main tree, problem board, open proposals, public research repositories, citations, arXiv, MathOverflow, Crossref and OpenAlex. Direct Google Scholar access was unavailable. The search cannot establish historical priority. This document distinguishes the scope of the result from acceptance by OMA or by any journal.

# Verification notes

## What the proof checker checks

The library uses Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` from [the manifest](lake-manifest.json). The script [tests/audit.py](tests/audit.py) checks for unexpected source modules, rejects a list of unchecked constructs, runs `leanchecker` on the eight project modules, and checks `#print axioms` on nineteen declarations. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. A lexical scan alone would be insufficient. The axiom and kernel checks matter.

The standalone copy of the original open statement is a proposition. The only use of `ConjectureB` as a premise is in the necessity direction of the equivalence. The proofs of `uniform_two`, `gap_lower` and `tie_iff` are unconditional given their displayed hypotheses. The imported R3 proof of `finite_range` uses the original Bellman definitions. See [source comparison](SOURCES.md) for precise edits.

The local verification on 30 December 2026 used one worker, the pinned dependencies and a separate build directory. All eight modules compiled and replayed successfully. All nineteen dependency checks passed. The [workflow](.github/workflows/check.yml) gives the separate Linux reproduction commands. Run `lake exe cache get` followed by `lake build` and `python3 -B tests/audit.py`. The optional switch `--lean-path` is for a prebuilt local library with `LEAN_PATH` and the Lean binaries already set. It skips only Lake’s environment wrapper.

## Relation to the mathematical proof

[PROOF.md](PROOF.md) gives the underlying argument with sharper variance bounds. The kernel proof uses the following relaxations, which make its numerical check a separate calculation. In Section 2's notation, $\rho$ is called j, $H$ is called m and $\alpha$ is called a inside BerryTwo.Data.

* Replace $e=[H-p]_+$ by $H$ in the adaptive bound. For $r>0$ the formal argument uses $t=r/S$. Take the nonnegative $W$ defined by $rW=S(V_r-r\xi)$. This yields an exact identity for the value and the claimed quadratic upper constraint for $W$ with the larger $t$.
* Replace both factors $1-w,1-y'$ in the variance upper bounds by one. The bound at an arm of mass $T$ and mean $z$ is $zr/[T(T+r)]$, proved by a one-step induction. The formal bound on the positive gap difference uses a quadratic inequality at every active state. For $X,Z$ as in Section 1 with $L=J_r(X,B)$, it proves $2tL\le(\mu X-y)^2+V+t^2(S+r)(J_r(Z,B)-L)$ for every $t\ge0$. Optimizing this scalar inequality gives the desired bound, including the case in which its quadratic coefficient vanishes.
* In the adaptive bound define $c(i)=i/[S(S+i/2)]$. With masses $a_0,b_0$ at the start, current masses $u,v$ and current means $x,y$, the quantity

  $$
    (y-x+t_0)^2+x(1/u-1/a_0)+y(1/v-1/b_0)
  $$

  has nonpositive expected increment for every fixed $t_0$, whichever arm is selected. Indeed the conditional variance $x(1-x)/(u+1)^2$ costs at most $x(1/u-1/(u+1))$, and similarly for $y$. After $i$ observations the two reciprocal decrements sum to at most $c(i)$. The positive part inequality $4t_0[y-x]_+\le(y-x+t_0)^2$ and the upper tangent of $c$ at $r/2$ give the one-step reward estimate in ly_reward. V_control sums it by Bellman induction. Setting $m=V_r/r-\xi$ and $t_0=2m-(\upsilon-\xi)$ gives $4m(m-(\upsilon-\xi))\le c(r/2)\xi+c(r)m$. If $4t_0-c(r)<0$, the same estimate follows directly by $m\ge0$. The lemma adaptive rescales by $S$.
* The formal version of the scalar inequality treats $X,Z,T$ as nonnegative unknowns satisfying the three quadratic upper constraints, in addition to the assumptions on $A,B$. An upper bound $q$ on such a root is checked by $q\ge d$ and $4q(q-d)\ge V$. The kernel therefore needs no implementation of a square root and no floating point operations.
* Each fixed-point natural number represents its value divided by $2^{30}$. All rounding directions are proved over the reals in the Round, Bounds and Limits sections. In particular every floor in a denominator has a strict positive lower bound when used. Any candidate violation of the scalar inequality is excluded by a proof for its containing box. The root box covers $[0,1]\times[0,2/5]\times[0,2]\times[0,3]$. Midpoint subdivisions share their boundary. The last coordinate's tail is excluded separately by Valid.k3.
* The generated CoverProof section checks 4,345 leaves. Each small group uses Lean's own kernel reduction. The soundness proof handles all boxes, including degenerate ones and boxes discarded as inconsistent. The theorem BerryTwo.good is independent of the program that guessed the tree. The separate exact rational Python certificate in [PROOF.md](PROOF.md) checks 3,781 leaves for the tighter estimates. Neither Python check nor the tree generator is required to verify UniformTwo.lean.

## Quantitative comparison

[BerryB/Quantitative.lean](BerryB/Quantitative.lean) keeps the surplus from one all-success path. The path has positive probability even when a denominator or numerator is arbitrarily close to zero. `small_at_contact` supplies the small-mean assumption exactly where it is used. `Track.streak` carries the surplus through the induction. `quantitative` and `gap_lower` give the lower bound on the actual first-action gap. `top_diff` and `tie_iff` cover strictness and the exact boundary cases. [BerryB.lean](BerryB.lean) uses `uniform_two` and `finite_range` to prove the equivalence.

## Known failure and sufficient tests

[Minimum.lean](BerryB/Minimum.lean) isolates a sufficient inequality in a local comparison of concentrations. Its `sufficient` theorem takes the local condition as a premise. [Integral.lean](BerryB/Integral.lean) proves strict comparison under an integer difference of the success parameters and ordering of the failure shapes. It needs no assumption about the open conjecture. [Success.lean](BerryB/Success.lean) applies that comparison to a reference prior and its posterior. The proof of `Integral.sufficient` has the open `OneWin` condition as a premise.

## Reproducible tests

* [tests/examples.py](tests/examples.py) uses a common positive integer denominator for each state in the original Bellman recursion, and rational arithmetic in a second computation via the exchange formula. It checks 690 distinct input tuples, 100 on the boundary $ny=2$, including very close concentrations, ties and unequal means. The tests include $n=0$.
* [tests/records.py](tests/records.py) checks 350 distinct inputs using both recursions. The 330 tests of the strict inequality include 30 ties at the failure child. The other 20 check a positive-part comparison under mass ordering with reversed failure shapes. This test covers the failure theorem and its consequences. It does not check the proposed sufficient condition after success.
* [tests/certificate.py](tests/certificate.py) checks the scalar inequality for the manuscript using exact rational endpoints. The separate Lean proof checks its own covering tree.
* [tests/sources.py](tests/sources.py) checks three pinned upstream texts over HTTPS. This step is optional and independent of Lean verification.

The kernel verifies the statements in the eight Lean files. Historical credit, correspondence to a real-world model and the prose derivation require separate judgment.
